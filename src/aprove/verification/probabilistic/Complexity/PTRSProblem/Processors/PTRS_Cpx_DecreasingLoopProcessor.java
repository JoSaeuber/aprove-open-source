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
import aprove.verification.dpframework.BasicStructures.TRSTerm;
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
     * determine the lower bound for a single probabilistic rules depending on the expected number of
     * compatible decreasing loops,
     * if the rule is deterministic fall back to algorithm for TRSs
     * otherwise: for every term in the rhs: find all decreasing loops and weigh them by multiplicity and probability
     * finally determines the maximum achievable expected number of compatible dec loops
     * @param rule the rewrite sequence to analyze, its lhs has to be linear
     * @param aborter passed on to the search for loops and for compatible selections
     * @return the proof for the lower bound found, or empty if the loops give no bound
     */
    private Optional<PTRSDecreasingLoopProof> analyze (final ProbabilisticRule rule, final Abortion  aborter) {
        // Deterministic case
        final TRSFunctionApplication lhs = rule.getLeft();
        if(rule.getRight().isDeterministic()) {
            final TRSTerm rhs = rule.getRight().getSupport().iterator().next();
            if (rhs.isVariable()){
                return Optional.empty();
            }
            return PTRS_Cpx_DecreasingLoopProcessor.analyzeDeterministic(rule, lhs, (TRSFunctionApplication) rhs, aborter);
        }

        // Probabilistic case: the loops are seen as a branching process. The expected number of loop
        // copies a single step creates decides the bound, see selectCompatibleLoops.
        final List<WeightedLoop> candidates = new ArrayList<>();
        final Set<DecreasingLoop> nonDecLoops = new LinkedHashSet<>();
        BigFraction expNonDecLoops = BigFraction.ZERO;
        for(final Map.Entry<Pair<TRSTerm, BigFraction>, Integer> e: rule.getRight().getProbabilityMapping().entrySet()) {
            final TRSTerm branch = e.getKey().getKey();
            if(branch.isVariable()) {
                continue;
            }
            final Set<DecreasingLoop> loops = findDecreasingLoops(lhs, (TRSFunctionApplication) branch, aborter);
            if (loops.isEmpty()) {
                continue;
            }
            // probability of the branch times its multiplicity in the multi-distribution
            final BigFraction weight = e.getKey().getValue().multiply(e.getValue());
            for (final DecreasingLoop loop : loops) {
                candidates.add(new WeightedLoop(e.getKey(), loop, weight));
            }

            final Set<DecreasingLoop> branchNonDecLoops = PTRS_Cpx_DecreasingLoopProcessor.independentNonDecreasingLoops(loops);
            nonDecLoops.addAll(branchNonDecLoops);
            expNonDecLoops = expNonDecLoops.add(weight.multiply(branchNonDecLoops.size()));
        }

        if (candidates.isEmpty()) {
            return Optional.empty();
        }

        // Non-decreasing loops reproduce an instance of lhs, so the copies never shrink. If they alone
        // create at least one copy in expectation, the expected runtime is infinite.
        if (expNonDecLoops.compareTo(BigFraction.ONE) >= 0) {
            return Optional.of(new PTRSDecreasingLoopProof(ComplexityValue.infinite(), rule, nonDecLoops));
        }

        final LoopSelection selection = selectCompatibleLoops(candidates, aborter);
        final int cmp = selection.expectedCopies().compareTo(BigFraction.ONE);
        if (cmp < 0) {
            return Optional.empty();
        }
        final ComplexityValue bound = cmp == 0 ? ComplexityValue.linear() : ComplexityValue.exponential();
        return Optional.of(new PTRSDecreasingLoopProof(bound, rule, selection.decreasingLoops()));
    }

    // ================================================================================
    // Selection of compatible loops (probabilistic case)
    // ================================================================================

    /**
     * A decreasing loop found in one branch of a probabilistic rule.
     *
     * @param branch the (term, probability) entry of the multi-distribution the loop lies in
     * @param loop the decreasing loop
     * @param weight the expected number of copies this loop creates in one step, i.e., the
     *        probability of the branch times its multiplicity
     */
    private record WeightedLoop(Pair<TRSTerm, BigFraction> branch, DecreasingLoop loop, BigFraction weight) {
    }

    /**
     * A compatible set of loops together with the expected number of copies they create in one step.
     *
     * @param loops the selected loops
     * @param expectedCopies the sum of the weights of loops
     */
    private record LoopSelection(List<WeightedLoop> loops, BigFraction expectedCopies) {

        /**
         * @return the selected loops without their branches and weights
         */
        Set<DecreasingLoop> decreasingLoops() {
            final Set<DecreasingLoop> res = new LinkedHashSet<>();
            this.loops.forEach(c -> res.add(c.loop()));
            return res;
        }
    }

    /**
     * Selects compatible loops such that the expected number of copies gives the best possible bound.
     * First, loops are added greedily in order of decreasing weight. If a better bound is still possible
     * and there are at most {@link Arguments#maxLoopsForExhaustiveSearch} candidates, all subsets are tried.
     *
     * @param candidates all loops found in the branches of the rule
     * @param aborter checked once per examined candidate or subset
     * @return the best selection found, possibly with less than one expected copy
     */
    private LoopSelection selectCompatibleLoops(final List<WeightedLoop> candidates, final Abortion aborter) {
        final List<WeightedLoop> sorted = new ArrayList<>(candidates);
        sorted.sort(Comparator.comparing(WeightedLoop::weight, Comparator.reverseOrder()));

        // greedy pass
        final List<WeightedLoop> greedy = new ArrayList<>();
        BigFraction greedyCopies = BigFraction.ZERO;
        for (final WeightedLoop candidate : sorted) {
            aborter.checkAbortion();
            greedy.add(candidate);
            if (PTRS_Cpx_DecreasingLoopProcessor.areCompatible(greedy)) {
                greedyCopies = greedyCopies.add(candidate.weight());
                if (greedyCopies.compareTo(BigFraction.ONE) > 0) {
                    return new LoopSelection(new ArrayList<>(greedy), greedyCopies);
                }
            } else {
                greedy.remove(greedy.size() - 1);
            }
        }
        LoopSelection best = new LoopSelection(new ArrayList<>(greedy), greedyCopies);

        // Only the class of the expected copies (< 1, = 1, > 1) decides the bound. Even the set of all
        // candidates is an upper bound for every subset, so if it cannot reach a better class than the
        // greedy selection, the exhaustive search cannot improve the bound. This also covers the case
        // that greedy already took all candidates.
        BigFraction totalCopies = BigFraction.ZERO;
        for (final WeightedLoop candidate : sorted) {
            totalCopies = totalCopies.add(candidate.weight());
        }
        if (PTRS_Cpx_DecreasingLoopProcessor.boundClass(totalCopies) <= PTRS_Cpx_DecreasingLoopProcessor.boundClass(greedyCopies)) {
            return best;
        }
        // the subsets are enumerated as bits of a long, so more than 62 candidates are never searched exhaustively
        if (sorted.size() > Math.min(this.args.maxLoopsForExhaustiveSearch, 62)) {
            return best;
        }

        // exhaustive search over all non-empty subsets
        final int n = sorted.size();
        for (long mask = 1; mask < (1L << n); mask++) {
            aborter.checkAbortion();
            final List<WeightedLoop> subset = new ArrayList<>();
            BigFraction copies = BigFraction.ZERO;
            for (int i = 0; i < n; i++) {
                if ((mask & (1L << i)) != 0) {
                    subset.add(sorted.get(i));
                    copies = copies.add(sorted.get(i).weight());
                }
            }
            // checking compatibility is the expensive part, so only do it if the subset reaches a better
            // class than the best selection so far; a larger value within the same class gives the same bound
            if (PTRS_Cpx_DecreasingLoopProcessor.boundClass(copies) <= PTRS_Cpx_DecreasingLoopProcessor.boundClass(best.expectedCopies())
                    || !PTRS_Cpx_DecreasingLoopProcessor.areCompatible(subset)) {
                continue;
            }
            best = new LoopSelection(subset, copies);
            if (copies.compareTo(BigFraction.ONE) > 0) {
                break;
            }
        }
        return best;
    }

    /**
     * @return -1 if the expected number of copies gives no bound (< 1), 0 for a linear bound (= 1),
     *         and 1 for an exponential bound (> 1)
     */
    private static int boundClass(final BigFraction expectedCopies) {
        return Integer.signum(expectedCopies.compareTo(BigFraction.ONE));
    }


    /**
     * Checks whether the selected loops can be used together. Loops in the same branch must be compatible
     * as in the deterministic case. Loops in different branches lie in different terms, so only their
     * substitutions have to be compatible, not their positions.
     *
     * @param selection the loops to check
     * @return true iff the selected loops are compatible
     */
    private static boolean areCompatible(final Collection<WeightedLoop> selection) {
        final Map<Pair<TRSTerm, BigFraction>, Set<DecreasingLoop>> loopsPerBranch = new LinkedHashMap<>();
        final Set<DecreasingLoop> allLoops = new LinkedHashSet<>();
        for (final WeightedLoop c : selection) {
            loopsPerBranch.computeIfAbsent(c.branch(), k -> new LinkedHashSet<>()).add(c.loop());
            allLoops.add(c.loop());
        }
        for (final Set<DecreasingLoop> loops : loopsPerBranch.values()) {
            if (!DecreasingLoopUtil.areCompatible(loops)) {
                return false;
            }
        }
        return DecreasingLoopUtil.haveCompatibleSubstitutions(allLoops);
    }

    /**
     * Figure out complexity for a rule in the deterministic case. Algorithm same as in CpxTrsDecreasingLoopProcessor.
     * @param rule the analyzed rewrite sequence lhs -> {1:rhs}, stored in the proof
     * @param lhs the lhs of rule
     * @param rhs the only term in the rhs of rule
     * @param aborter checked once per position of rhs
     * @return the proof for the best lower bound found, if any
     */
    private static Optional<PTRSDecreasingLoopProof> analyzeDeterministic(final ProbabilisticRule rule,
                                                                          final TRSFunctionApplication lhs,
                                                                          final TRSFunctionApplication rhs,
                                                                          final Abortion aborter) {
        final Set<DecreasingLoop> loops = PTRS_Cpx_DecreasingLoopProcessor.findDecreasingLoops(lhs, rhs, aborter);
        for (final DecreasingLoop loop : loops) {
            if (loop.isNonDecreasing()) {
                return Optional.of(new PTRSDecreasingLoopProof(ComplexityValue.infinite(), rule, Collections.singleton(loop)));
            }
        }
        return PTRS_Cpx_DecreasingLoopProcessor.proofFromDecreasingLoops(rule, loops);
    }

    /**
     * Selects the non-decreasing loops of one branch that can be counted as separate copies, i.e., whose
     * positions are independent.
     *
     * @param loops all loops found in one branch
     * @return all non-decreasing loops if their positions are pairwise independent, otherwise only the first one
     */
    private static Set<DecreasingLoop> independentNonDecreasingLoops(final Set<DecreasingLoop> loops) {
        final Set<DecreasingLoop> nonDecLoops = new LinkedHashSet<>();
        for (final DecreasingLoop loop : loops) {
            if (loop.isNonDecreasing()) {
                nonDecLoops.add(loop);
            }
        }
        final Set<Position> positions = new LinkedHashSet<>();
        nonDecLoops.forEach(loop -> positions.add(loop.getPi()));
        if (nonDecLoops.size() <= 1 || DecreasingLoopUtil.areIndependent(positions)) {
            return nonDecLoops;
        }
        // overlapping copies must not be counted twice, a single loop is always safe
        return Collections.singleton(nonDecLoops.iterator().next());
    }

    /**
     * Searches all positions of rhs for decreasing loops of the rewrite sequence lhs ->+ rhs,
     * as in searchRecursiveCalls of CpxTrsDecreasingLoopProcessor.
     *
     * @param lhs the linear lhs of the rewrite sequence
     * @param rhs one term of the rhs, i.e., the whole rhs in the deterministic case or one branch otherwise
     * @param aborter checked once per position
     * @return all decreasing loops found, including non-decreasing ones, in the order of their positions
     */
    private static Set<DecreasingLoop> findDecreasingLoops(final TRSFunctionApplication lhs,
                                                           final TRSFunctionApplication rhs,
                                                           final Abortion aborter) {
        final Set<DecreasingLoop> loops = new LinkedHashSet<>();
        for (final Pair<Position, TRSTerm> p : rhs.getPositionsWithSubTerms()) {
            aborter.checkAbortion();
            DecreasingLoopUtil.findDecreasingLoop(lhs, rhs, p.x).ifPresent(loops::add);
        }
        return loops;
    }

    /**
     * Turns the (decreasing, not non-decreasing) loops found for rule into a proof, as in
     * CpxTrsDecreasingLoopProcessor: two compatible loops give an exponential lower bound,
     * a single loop gives a linear one.
     * @param rule the analyzed rewrite sequence, stored in the proof
     * @param loops the decreasing loops found for rule
     * @return the proof, or empty if loops is empty
     */
    private static Optional<PTRSDecreasingLoopProof> proofFromDecreasingLoops(final ProbabilisticRule rule,
                                                                              final Set<DecreasingLoop> loops) {
        if (loops.isEmpty()) {
            return Optional.empty();
        }
        for (Pair<DecreasingLoop, DecreasingLoop> p : Collection_Util.getPairs(loops)) {
            final Set<DecreasingLoop> pair = new LinkedHashSet<>();
            pair.add(p.x);
            pair.add(p.y);
            if (DecreasingLoopUtil.areCompatible(pair)) {
                return Optional.of(new PTRSDecreasingLoopProof(ComplexityValue.exponential(), rule, pair));
            }
        }
        return Optional.of(new PTRSDecreasingLoopProof(ComplexityValue.linear(), rule, Collections.singleton(loops.iterator().next())));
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

        /**
         * @param lowerBound the lower bound that was shown
         * @param rule the (linearized) rewrite sequence in which the loops were found
         * @param loops the loops that give rise to the lower bound
         */
        public PTRSDecreasingLoopProof(final ComplexityValue lowerBound,
                                       final ProbabilisticRule rule,
                                       final  Set<DecreasingLoop> loops) {
            this.lowerBound = lowerBound;
            this.rule = rule;
            this.loops = loops;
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
         * Maximal number of loops in a probabilistic rule for which all subsets are tried when selecting
         * compatible loops. Above this, only the greedy selection is used.
         */
        public int maxLoopsForExhaustiveSearch = 10;
    }
}
