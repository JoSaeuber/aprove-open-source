package aprove.verification.probabilistic.Complexity.PTRSProblem.Processors;

import aprove.cli.Certifier;
import aprove.runtime.Options;
import aprove.verification.dpframework.BasicStructures.RewriteStrategy;
import aprove.prooftree.Export.Utility.*;
import aprove.prooftree.Proofs.*;
import aprove.strategies.Abortions.*;
import aprove.strategies.Annotations.*;
import aprove.verification.complexity.LowerBounds.Util.DecreasingLoop;
import aprove.verification.complexity.LowerBounds.Util.DecreasingLoopUtil;
import aprove.verification.complexity.LowerBounds.Util.Renaming.RenamingCentral;
import aprove.verification.dpframework.BasicStructures.Position;
import aprove.verification.dpframework.BasicStructures.TRSFunctionApplication;
import aprove.verification.dpframework.BasicStructures.TRSSubstitution;
import aprove.verification.dpframework.BasicStructures.TRSTerm;
import aprove.verification.dpframework.Utility.NonLoop.Utils;
import aprove.verification.dpframework.Result;
import aprove.verification.oldframework.BasicStructures.Substitution;
import aprove.verification.oldframework.Utility.GenericStructures.Pair;
import aprove.verification.probabilistic.BasicStructures.ProbabilisticRule;
import aprove.verification.probabilistic.Complexity.PTRSProblem.*;
import aprove.verification.complexity.TruthValue.*;
import aprove.verification.dpframework.*;
import aprove.verification.oldframework.Utility.*;
import org.apache.commons.math3.fraction.BigFraction;

import java.util.*;
import java.util.function.Function;
import java.util.function.Predicate;
import java.util.logging.*;

/**
 * Processor that searches for decreasing loops and then tries to find an asymptotic
 * lower bound for the expected run time of a PTRS.
 *
 * @author Jonas Säuberlich
 * @version $Id$
 */
public class PTRS_Cpx_DecreasingLoopProcessor extends PTRS_Cpx_Processor{

    private static final Logger log = Logger.getLogger("aprove.verification.probabilistic.Complexity.PTRSProblem.Processors.PTRS_Cpx_DecreasingLoopProcessor");

    private final Arguments args;

    @ParamsViaArgumentObject
    public PTRS_Cpx_DecreasingLoopProcessor(final Arguments args) {
        this.args = args;
    }


    // ================================================================================
    // isApplicable
    // ================================================================================

    /**
     * The processor is applicable to PTRSs with full or (sequential) innermost rewriting.
     *
     * Outermost and parallel strategies are excluded: narrowing does not respect outermost
     * redex selection, and under parallel rewriting several redexes are contracted in one step,
     * so the expected number of steps of a found loop is no lower bound anymore.
     * E.g., for f(s(x)) -> {1: g(f(x))} and g(y) -> {1: a}, every outermost derivation has at most
     * two steps, but the rule is a decreasing loop.
     *
     * For innermost, rewrite sequences whose lhs may contain a redex below the root are skipped
     * during the analysis, see {@link PTRSNarrower#mayHaveRedexBelowRoot}. As there, proofs cannot be certified.
     */
    @Override
    protected boolean isCpxPTRSApplicable(PTRS_Cpx_Problem obl) {
        final RewriteStrategy strategy = obl.getRewriteStrategy();
        return (strategy == RewriteStrategy.FULL || strategy == RewriteStrategy.INNERMOST)
            && !obl.getProbabilisticRules().isEmpty()
            && Options.certifier == Certifier.NONE;
    }

    // ================================================================================
    // Processing
    // ================================================================================


    /**
     * determines whether we can find an asymptotic lower bound of the expected runtime of a PTRS,
     * responsible for narrowing and choosing the concrete loop candidates
     * @param cpxPtrs PTRS to be analyzed
     * @param aborter checked once per narrowing step
     * @return unsuccessful if no lower bound can be found, otherwise linear, exponential, or infinite lower bound
     * @throws AbortionException if the analysis is aborted, e.g., by a timeout
     */
    @Override
    protected Result processCpxPTRS(PTRS_Cpx_Problem cpxPtrs, Abortion aborter) throws AbortionException {
        PTRS_Cpx_DecreasingLoopProblem problem = PTRS_Cpx_DecreasingLoopProblem.initial(cpxPtrs);
        Optional<Result> res = processObligation(problem, aborter);
        // narrow problem until result can be found or no further narrowing step possible
        // TODO: stop only at a certain depth or when we've found the strictest lower bound possible (i.e. probably infinite)
        while(!res.isPresent()){
            aborter.checkAbortion();
            problem = problem.narrow(aborter);
            if (problem.getTodo().isEmpty()) {
                return ResultFactory.unsuccessful();
            }
            res = processObligation(problem, aborter);
        }
        return res.get();
    }

    /**
     * given concrete decreasing loop candidates, determines whether there is a lower bound, analyzes rule separately
     * @param problem all decreasing loop candidates
     * @param aborter checked once per rewrite sequence
     * @return empty if no lower bound was found or the concrete lower bound
     */
    private Optional<Result> processObligation(final PTRS_Cpx_DecreasingLoopProblem problem, final Abortion aborter) {
        final RenamingCentral renamingCentral = RenamingCentral.create(problem.getUsedNames());
        PTRSDecreasingLoopProof best = null;

        final PTRS_Cpx_Problem ptrs = problem.getPtrs();
        for (ProbabilisticRule toAnalyze : problem.getTodo()) {
            // for innermost, the first step of the sequence must be an innermost step on every instance of
            // its lhs; such sequences stay in todo, since narrowing may instantiate the lhs so that it holds
            if (ptrs.isInnermost() && PTRSNarrower.mayHaveRedexBelowRoot(toAnalyze.getLeft(), ptrs.getPR())) {
                continue;
            }
            // linearize the lhs, so that every variable has a unique position in it
            ProbabilisticRule linearToAnalyze = PTRS_Cpx_DecreasingLoopProcessor.linearize(toAnalyze, renamingCentral);
            aborter.checkAbortion();
            Optional<PTRSDecreasingLoopProof> res = analyze(linearToAnalyze, aborter);
            if (res.isPresent() && (best == null || res.get().getLowerBound().compareTo(best.getLowerBound()) > 0)) {
                best = res.get();
                if (best.getLowerBound().isInfinite()) {
                    break;
                }
            }
        }
        if (best == null) {
            return Optional.empty();
        }
        return Optional.of(ResultFactory.provedWithValue(ComplexityYNM.createLower(best.getLowerBound()), best));
    }


    /**
     * Determines the lower bound for a single rewrite sequence lhs ->+ {p_1: r_1, ..., p_k: r_k}.
     *
     * The loops are seen as a branching process: every branch r_b creates copies of the loop, and
     * mu = sum_b weight_b * (number of loop occurrences used in r_b) is the expected number of copies
     * created by one step, where weight_b is the probability of r_b times its multiplicity.
     * First, non-decreasing loops are counted, see {@link #maxNonOverlapping}: if they alone give mu >= 1,
     * the expected runtime is infinite. Otherwise, the compatible decreasing loops with the largest mu are
     * selected, see {@link #selectCompatibleLoops}: mu = 1 gives a linear and mu > 1 an exponential bound.
     * A deterministic rule is the special case of a single branch with weight 1.
     *
     * @param rule the rewrite sequence to analyze, its lhs has to be linear
     * @param aborter passed on to the search for loops and for compatible selections
     * @return the proof for the lower bound found, or empty if the loops give no bound
     */
    private Optional<PTRSDecreasingLoopProof> analyze(final ProbabilisticRule rule, final Abortion aborter) {
        final TRSFunctionApplication lhs = rule.getLeft();
        final List<Branch> branches = new ArrayList<>();
        for (final Map.Entry<Pair<TRSTerm, BigFraction>, Integer> e : rule.getRight().getProbabilityMapping().entrySet()) {
            final TRSTerm term = e.getKey().getKey();
            if (term.isVariable()) {
                continue;
            }
            final Map<Position, DecreasingLoop> loops = PTRS_Cpx_DecreasingLoopProcessor.findDecreasingLoops(lhs, (TRSFunctionApplication) term, aborter);
            if (!loops.isEmpty()) {
                // probability of the branch times its multiplicity in the multi-distribution
                final BigFraction weight = e.getKey().getValue().multiply(e.getValue());
                branches.add(new Branch((TRSFunctionApplication) term, weight, loops));
            }
        }
        if (branches.isEmpty()) {
            return Optional.empty();
        }

        // Non-decreasing loops reproduce an instance of lhs, so the copies never shrink. If they alone
        // create at least one copy in expectation, the expected runtime is infinite.
        final LoopSelection nonDec = PTRS_Cpx_DecreasingLoopProcessor.maxNonOverlapping(lhs, branches);
        if (nonDec.expectedCopies().compareTo(BigFraction.ONE) >= 0) {
            return Optional.of(new PTRSDecreasingLoopProof(ComplexityValue.infinite(), rule, nonDec.loops(), nonDec.expectedCopies()));
        }

        final LoopSelection selection = this.selectCompatibleLoops(branches, aborter);
        final int cmp = selection.expectedCopies().compareTo(BigFraction.ONE);
        if (cmp < 0) {
            // A single decreasing loop gives a linear bound without any condition on its result
            // substitution. In the probabilistic case, the conditions are kept, since copies of
            // different branches are combined.
            if (rule.getRight().isDeterministic()) {
                final DecreasingLoop loop = branches.getFirst().loops().values().iterator().next();
                return Optional.of(new PTRSDecreasingLoopProof(ComplexityValue.linear(), rule, Collections.singleton(loop), BigFraction.ONE));
            }
            return Optional.empty();
        }
        final ComplexityValue bound = cmp == 0 ? ComplexityValue.linear() : ComplexityValue.exponential();
        return Optional.of(new PTRSDecreasingLoopProof(bound, rule, selection.loops(), selection.expectedCopies()));
    }

    // ================================================================================
    // Counting loop occurrences
    // ================================================================================

    /**
     * A term of the rhs of the analyzed rewrite sequence that contains at least one loop.
     *
     * @param term the term
     * @param weight the expected number of times this term is created by one step, i.e., its probability
     *        times its multiplicity in the multi-distribution
     * @param loops the loop at each position of term, see {@link #findDecreasingLoops}
     */
    private record Branch(TRSFunctionApplication term, BigFraction weight, Map<Position, DecreasingLoop> loops) {
    }

    /**
     * A set of loops together with the expected number of copies they create in one step.
     *
     * @param loops the selected loops
     * @param expectedCopies mu, i.e., the sum of the weights of the branches of the loops
     */
    private record LoopSelection(Set<DecreasingLoop> loops, BigFraction expectedCopies) {

        static final LoopSelection EMPTY = new LoopSelection(Collections.emptySet(), BigFraction.ZERO);
    }

    /**
     * Maximal set of occurrences in a term, see {@link #maxOccurrences}.
     *
     * @param count the number of occurrences
     * @param positions their positions
     */
    private record Occurrences(int count, List<Position> positions) {

        static final Occurrences EMPTY = new Occurrences(0, Collections.emptyList());

        Occurrences plus(final Occurrences other) {
            if (other.count == 0) {
                return this;
            }
            if (this.count == 0) {
                return other;
            }
            final List<Position> all = new ArrayList<>(this.positions);
            all.addAll(other.positions);
            return new Occurrences(this.count + other.count, all);
        }
    }

    /**
     * Computes a maximal set of occurrences in term such that no two of them overlap: an occurrence at
     * position q lies either parallel to an occurrence at p or below p.h for one of the holes h of p.
     * Without holes, the occurrences are at pairwise parallel positions. This is a dynamic programming
     * over the term, as Algorithm 9 in Kassing's thesis:
     * beta(p) = sum over the children c of p of alpha(c),
     * alpha(p) = max(beta(p), 1 + sum over the holes h of p of alpha(p.h)) if there is an occurrence at p,
     * and alpha(p) = beta(p) otherwise.
     *
     * @param term the term to search
     * @param isOccurrence decides whether there is an occurrence at a position of term
     * @param holes the positions relative to an occurrence below which further occurrences may lie
     * @return a maximal set of occurrences
     */
    private static Occurrences maxOccurrences(final TRSTerm term,
                                              final Predicate<Position> isOccurrence,
                                              final Function<Position, List<Position>> holes) {
        return PTRS_Cpx_DecreasingLoopProcessor.maxOccurrences(term, term, Position.EPSILON, isOccurrence, holes, new HashMap<>());
    }

    /**
     * See {@link #maxOccurrences(TRSTerm, Predicate, Function)}.
     *
     * @param subterm the subterm of term at position p
     * @param memo alpha for all positions computed so far, since a subterm is reached both as a child and
     *        through a hole
     */
    private static Occurrences maxOccurrences(final TRSTerm term,
                                              final TRSTerm subterm,
                                              final Position p,
                                              final Predicate<Position> isOccurrence,
                                              final Function<Position, List<Position>> holes,
                                              final Map<Position, Occurrences> memo) {
        if (subterm.isVariable()) {
            return Occurrences.EMPTY;
        }
        final Occurrences known = memo.get(p);
        if (known != null) {
            return known;
        }
        Occurrences beta = Occurrences.EMPTY;
        final List<TRSTerm> arguments = ((TRSFunctionApplication) subterm).getArguments();
        for (int i = 0; i < arguments.size(); i++) {
            beta = beta.plus(PTRS_Cpx_DecreasingLoopProcessor.maxOccurrences(term, arguments.get(i), p.append(i), isOccurrence, holes, memo));
        }
        Occurrences alpha = beta;
        if (isOccurrence.test(p)) {
            Occurrences take = new Occurrences(1, Collections.singletonList(p));
            for (final Position hole : holes.apply(p)) {
                final Position q = p.append(hole);
                take = take.plus(PTRS_Cpx_DecreasingLoopProcessor.maxOccurrences(term, term.getSubterm(q), q, isOccurrence, holes, memo));
            }
            if (take.count() > beta.count()) {
                alpha = take;
            }
        }
        memo.put(p, alpha);
        return alpha;
    }

    /**
     * Counts the non-decreasing loops, i.e., the instances of lhs in the branches. Two instances may be
     * nested if one lies below a variable position of the other one (maxNO in Kassing's thesis, Thm. 9.2.6).
     * As lhs is linear, every instance can be rewritten with the analyzed rewrite sequence, so no conditions on
     * the result substitutions are needed.
     *
     * @param lhs the linear lhs of the analyzed rewrite sequence
     * @param branches the branches of the rewrite sequence
     * @return the non-decreasing loops of a maximal set of non-overlapping instances in every branch, together
     *         with the expected number of instances
     */
    private static LoopSelection maxNonOverlapping(final TRSFunctionApplication lhs, final List<Branch> branches) {
        final List<Position> varPositions = new ArrayList<>();
        lhs.getVariablePositions().values().forEach(varPositions::addAll);
        final Set<DecreasingLoop> loops = new LinkedHashSet<>();
        BigFraction copies = BigFraction.ZERO;
        for (final Branch b : branches) {
            final Occurrences occ = PTRS_Cpx_DecreasingLoopProcessor.maxOccurrences(b.term(),
                    p -> b.loops().containsKey(p) && b.loops().get(p).isNonDecreasing(),
                    p -> varPositions);
            occ.positions().forEach(p -> loops.add(b.loops().get(p)));
            copies = copies.add(b.weight().multiply(occ.count()));
        }
        return new LoopSelection(loops, copies);
    }

    // ================================================================================
    // Selection of compatible loops
    // ================================================================================

    /**
     * Selects compatible loops with the largest expected number of copies.
     *
     * Two loops have the same type iff they have the same abstracted lhs, i.e., the same pumping substitution.
     * For a set of types T, a loop of a type in T can be used iff its result substitution does not interfere
     * with the pumping substitutions of T, see {@link DecreasingLoopUtil#doesNotInterfere}. Every set of such
     * loops whose positions are parallel within each branch is compatible. So for each set of types with
     * commuting pumping substitutions, the maximal number of usable loops at parallel positions is
     * computed for every branch, see {@link #maxOccurrences}. If {@link Arguments#nestedDecreasingLoops}
     * is set, loops may also be nested below the non-abstracted variables of each other.
     *
     * All sets of types are tried if there are at most {@link Arguments#maxTypesForExhaustiveSearch} types,
     * otherwise types are added greedily.
     *
     * @param branches the branches of the rewrite sequence
     * @param aborter checked once per examined set of types
     * @return the best selection found, possibly with less than one expected copy
     */
    private LoopSelection selectCompatibleLoops(final List<Branch> branches, final Abortion aborter) {
        final Map<TRSTerm, TRSSubstitution> thetaOfType = new LinkedHashMap<>();
        for (final Branch b : branches) {
            for (final DecreasingLoop loop : b.loops().values()) {
                thetaOfType.computeIfAbsent(loop.getAbstractedLhs(), t -> loop.theta());
            }
        }
        final List<TRSTerm> types = new ArrayList<>(thetaOfType.keySet());
        final int n = types.size();
        final boolean[][] commute = new boolean[n][n];
        for (int i = 0; i < n; i++) {
            for (int j = 0; j < n; j++) {
                commute[i][j] = i == j || Utils.commutative(thetaOfType.get(types.get(i)), thetaOfType.get(types.get(j)));
            }
        }

        LoopSelection best = LoopSelection.EMPTY;
        // the sets of types are enumerated as bits of a long, so more than 62 types are never searched exhaustively
        if (n <= Math.min(this.args.maxTypesForExhaustiveSearch, 62)) {
            for (long mask = 1; mask < (1L << n); mask++) {
                aborter.checkAbortion();
                final List<Integer> set = new ArrayList<>();
                for (int i = 0; i < n; i++) {
                    if ((mask & (1L << i)) != 0) {
                        set.add(i);
                    }
                }
                if (!PTRS_Cpx_DecreasingLoopProcessor.pairwiseCommute(set, commute)) {
                    continue;
                }
                final LoopSelection s = this.evaluate(branches, PTRS_Cpx_DecreasingLoopProcessor.typesOf(set, types), thetaOfType);
                if (s.expectedCopies().compareTo(best.expectedCopies()) > 0) {
                    best = s;
                    if (best.expectedCopies().compareTo(BigFraction.ONE) > 0) {
                        break;
                    }
                }
            }
            return best;
        }

        // greedy: try the types in order of the copies they create alone, keep a type if it does not make the selection worse
        final List<Integer> order = new ArrayList<>();
        final Map<Integer, BigFraction> alone = new HashMap<>();
        for (int i = 0; i < n; i++) {
            aborter.checkAbortion();
            order.add(i);
            alone.put(i, this.evaluate(branches, Collections.singleton(types.get(i)), thetaOfType).expectedCopies());
        }
        order.sort(Comparator.comparing(alone::get, Comparator.reverseOrder()));
        final List<Integer> set = new ArrayList<>();
        for (final int i : order) {
            aborter.checkAbortion();
            set.add(i);
            if (PTRS_Cpx_DecreasingLoopProcessor.pairwiseCommute(set, commute)) {
                final LoopSelection s = this.evaluate(branches, PTRS_Cpx_DecreasingLoopProcessor.typesOf(set, types), thetaOfType);
                if (s.expectedCopies().compareTo(best.expectedCopies()) >= 0) {
                    best = s;
                    if (best.expectedCopies().compareTo(BigFraction.ONE) > 0) {
                        break;
                    }
                    continue;
                }
            }
            set.removeLast();
        }
        return best;
    }

    /**
     * Computes the maximal number of usable loops of the given types in every branch, see
     * {@link #selectCompatibleLoops}.
     *
     * @param branches the branches of the rewrite sequence
     * @param selectedTypes the abstracted lhss of the types that may be used
     * @param thetaOfType the pumping substitution of every type
     * @return the selected loops and the expected number of copies they create
     */
    private LoopSelection evaluate(final List<Branch> branches,
                                   final Set<TRSTerm> selectedTypes,
                                   final Map<TRSTerm, TRSSubstitution> thetaOfType) {
        final List<TRSSubstitution> thetas = new ArrayList<>();
        selectedTypes.forEach(t -> thetas.add(thetaOfType.get(t)));
        final Set<DecreasingLoop> loops = new LinkedHashSet<>();
        BigFraction copies = BigFraction.ZERO;
        for (final Branch b : branches) {
            final Map<Position, DecreasingLoop> usable = new HashMap<>();
            b.loops().forEach((p, loop) -> {
                if (selectedTypes.contains(loop.getAbstractedLhs()) && DecreasingLoopUtil.doesNotInterfere(loop.sigma(), thetas)) {
                    usable.put(p, loop);
                }
            });
            if (usable.isEmpty()) {
                continue;
            }
            final Function<Position, List<Position>> holes = this.args.nestedDecreasingLoops
                    ? p -> PTRS_Cpx_DecreasingLoopProcessor.nonAbstractedVariablePositions(usable.get(p))
                    : p -> Collections.emptyList();
            final Occurrences occ = PTRS_Cpx_DecreasingLoopProcessor.maxOccurrences(b.term(), usable::containsKey, holes);
            occ.positions().forEach(p -> loops.add(usable.get(p)));
            copies = copies.add(b.weight().multiply(occ.count()));
        }
        return new LoopSelection(loops, copies);
    }

    /**
     * @return the variable positions of the abstracted lhs of loop that are variable positions of its lhs
     *         as well, i.e., that were not abstracted
     */
    private static List<Position> nonAbstractedVariablePositions(final DecreasingLoop loop) {
        final List<Position> res = new ArrayList<>();
        for (final List<Position> positions : loop.getAbstractedLhs().getVariablePositions().values()) {
            for (final Position q : positions) {
                if (loop.getLhs().getSubterm(q).isVariable()) {
                    res.add(q);
                }
            }
        }
        return res;
    }

    /**
     * @return true iff commute[i][j] holds for all i, j in set
     */
    private static boolean pairwiseCommute(final List<Integer> set, final boolean[][] commute) {
        for (final int i : set) {
            for (final int j : set) {
                if (!commute[i][j]) {
                    return false;
                }
            }
        }
        return true;
    }

    /**
     * @return the types at the given indices
     */
    private static Set<TRSTerm> typesOf(final List<Integer> indices, final List<TRSTerm> types) {
        final Set<TRSTerm> res = new LinkedHashSet<>();
        indices.forEach(i -> res.add(types.get(i)));
        return res;
    }

    /**
     * Searches all positions of rhs for decreasing loops of the rewrite sequence lhs ->+ rhs,
     * as in searchRecursiveCalls of CpxTrsDecreasingLoopProcessor.
     *
     * TODO: {@link DecreasingLoopUtil#abstractLhs} fixes one abstraction per position, so there is at most
     * one loop per position. Other abstractions could give loops of further types.
     *
     * @param lhs the linear lhs of the rewrite sequence
     * @param rhs one term of the rhs, i.e., the whole rhs in the deterministic case or one branch otherwise
     * @param aborter checked once per position
     * @return the loop at each position where one was found, including non-decreasing ones
     */
    private static Map<Position, DecreasingLoop> findDecreasingLoops(final TRSFunctionApplication lhs,
                                                                     final TRSFunctionApplication rhs,
                                                                     final Abortion aborter) {
        final Map<Position, DecreasingLoop> loops = new LinkedHashMap<>();
        for (final Pair<Position, TRSTerm> p : rhs.getPositionsWithSubTerms()) {
            aborter.checkAbortion();
            DecreasingLoopUtil.findDecreasingLoop(lhs, rhs, p.x).ifPresent(loop -> loops.put(p.x, loop));
        }
        return loops;
    }




    // ================================================================================
    // Utils
    // ================================================================================

    /**
     * Makes the lhs of rule linear by replacing every variable that occurs more than once in it by a
     * fresh constant, as in CpxTrsDecreasingLoopProcessor. The same substitution is applied to the rhs.
     *
     * @param rule the rewrite sequence to linearize
     * @param renamingCentral provides the fresh constants
     * @return rule itself if its lhs is already linear, otherwise the linearized rule
     */
    private static ProbabilisticRule linearize(final ProbabilisticRule rule, final RenamingCentral renamingCentral) {
        final TRSFunctionApplication lhs = rule.getLeft();
        if (lhs.isLinear()) {
            return rule;
        }
        final Substitution sigma = DecreasingLoopUtil.linearizingSubstitution(lhs, renamingCentral);
        return PTRSNarrower.applySubstitution(rule, sigma);
    }


    // ================================================================================
    // Proof
    // ================================================================================

    /**
     * Proof for a lower bound that results from decreasing loops.
     */
    public static class PTRSDecreasingLoopProof extends Proof.DefaultProof {

        private final ComplexityValue lowerBound;
        private final ProbabilisticRule rule;
        private final Set<DecreasingLoop> loops;
        private final BigFraction expectedCopies;

        /**
         * @param lowerBound the lower bound that was shown
         * @param rule the (linearized) rewrite sequence in which the loops were found
         * @param loops the loops that give rise to the lower bound
         * @param expectedCopies the expected number of copies of the loops created by one step
         */
        public PTRSDecreasingLoopProof(final ComplexityValue lowerBound,
                                       final ProbabilisticRule rule,
                                       final Set<DecreasingLoop> loops,
                                       final BigFraction expectedCopies) {
            this.lowerBound = lowerBound;
            this.rule = rule;
            this.loops = loops;
            this.expectedCopies = expectedCopies;
        }

        @Override
        public String export(final Export_Util o, final VerbosityLevel level) {
            final StringBuilder sb = new StringBuilder();
            sb.append(o.escape("The following loop(s) give(s) rise to the lower bound "))
                    .append(this.lowerBound.export(o, o.Omega()))
                    .append(o.escape(":"))
                    .append(o.newline());
            for (final DecreasingLoop loop : this.loops) {
                sb.append(loop.export(o)).append(o.newline());
            }
            if (!this.rule.isDeterministic()) {
                sb.append(o.escape("The loop(s) were found in the following rewrite sequence:"))
                        .append(o.newline())
                        .append(this.rule.export(o))
                        .append(o.newline())
                        .append(o.escape("The expected number of copies of the loop(s) created by one step is "
                                + this.expectedCopies + "."))
                        .append(o.newline());
            }
            return sb.toString();
        }

        /**
         * @return the lower bound shown by this proof
         */
        public ComplexityValue getLowerBound() {
            return lowerBound;
        }
    }

    // ================================================================================
    // Arguments
    // ================================================================================

    /**
     * Arguments of the processor that can be set in the strategy.
     */
    public static class Arguments {

        /**
         * Maximal number of loop types (i.e., distinct abstracted lhss) in a rewrite sequence for which all sets
         * of types are tried when selecting compatible loops. Above this, types are added greedily.
         */
        public int maxTypesForExhaustiveSearch = 10;

        /**
         * If set, decreasing loops may also be nested below a non-abstracted variable of another loop,
         * instead of only lying at parallel positions. E.g., f(s(x), y) -> f(x, f(x, y)) then gets an
         * exponential lower bound. This is not proven for loops of several types, so it is off by default.
         */
        public boolean nestedDecreasingLoops = false;
    }
}
