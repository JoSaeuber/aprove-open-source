package aprove.verification.probabilistic.Complexity.PTRSProblem.Processors;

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
import aprove.verification.oldframework.Utility.GenericStructures.HashMultiSet;
import aprove.verification.oldframework.Utility.GenericStructures.Pair;
import aprove.verification.probabilistic.BasicStructures.MultiDistribution;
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

    @Override
    protected boolean isCpxPTRSApplicable(PTRS_Cpx_Problem obl) {
        return false;
    }

    // ================================================================================
    // Processing
    // ================================================================================

    @Override
    protected Result processCpxPTRS(PTRS_Cpx_Problem cpxTrs, Abortion aborter) throws AbortionException {
        PTRS_Cpx_DecreasingLoopProblem problem = PTRS_Cpx_DecreasingLoopProblem.initial(cpxTrs);
        Optional<Result> res = processObligation(problem, aborter);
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

    private Optional<Result> processObligation(final PTRS_Cpx_DecreasingLoopProblem problem, final Abortion aborter) {
        final RenamingCentral renamingCentral = RenamingCentral.create(problem.getUsedNames());
        PTRSDecreasingLoopProof best = null;

        for (ProbabilisticRule toAnalyze : problem.getTodo()) {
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


    private Optional<PTRSDecreasingLoopProof> analyze (final ProbabilisticRule rule, final Abortion  aborter) {
        final TRSFunctionApplication lhs = rule.getLeft();
        if(rule.getRight().isDeterministic()) {
            final TRSTerm rhs = rule.getRight().getSupport().iterator().next();
            if (rhs.isVariable()){
                return Optional.empty();
            }
            return PTRS_Cpx_DecreasingLoopProcessor.analyzeDeterministic(rule, lhs, (TRSFunctionApplication) rhs, aborter);
        }

        // Probabilistic case: the loops are seen as a branching process. expDecLoops is the expected
        // number of loop copies a single step creates, expNonDecLoops the same for non-decreasing loops only.
        final List<Set<DecreasingLoop>> loopsPerBranch = new ArrayList<>();
        final Set<DecreasingLoop> nonDecLoops = new LinkedHashSet<>();
        BigFraction expDecLoops = BigFraction.ZERO;
        BigFraction expNonDecLoops = BigFraction.ZERO;
        for(final Map.Entry<Pair<TRSTerm, BigFraction>, Integer> e: rule.getRight().getProbabilityMapping().entrySet()) {
            final TRSTerm branch = e.getKey().getKey();
            if(branch.isVariable()) {
                continue;
            }
            final Set<DecreasingLoop> loops = findDecreasingLoops(lhs, (TRSFunctionApplication) branch, aborter);
            if (!loops.isEmpty()) {
                // TODO: only include compatible loops -> one version greedy per step, one version over all branches
                // probability of the branch times its multiplicity in the multi-distribution
                final BigFraction weight = e.getKey().getValue().multiply(e.getValue());
                loopsPerBranch.add(loops);
                expDecLoops = expDecLoops.add(weight.multiply(loops.size()));

                final Set<DecreasingLoop> branchNonDecLoops = PTRS_Cpx_DecreasingLoopProcessor.independentNonDecreasingLoops(loops);
                nonDecLoops.addAll(branchNonDecLoops);
                expNonDecLoops = expNonDecLoops.add(weight.multiply(branchNonDecLoops.size()));
            }
        }

        if (loopsPerBranch.isEmpty()) {
            return Optional.empty();
        }

        // Non-decreasing loops reproduce an instance of lhs, so the copies never shrink. If they alone
        // create at least one copy in expectation, the expected runtime is infinite.
        if (expNonDecLoops.compareTo(BigFraction.ONE) >= 0) {
            return Optional.of(new PTRSDecreasingLoopProof(ComplexityValue.infinite(), rule, nonDecLoops));
        }

        final int cmp = expDecLoops.compareTo(BigFraction.ONE);
        if(cmp < 0){
            return Optional.empty();
        }
        for (final Set<DecreasingLoop> loops : loopsPerBranch) {
            if (!DecreasingLoopUtil.areCompatible(loops)) {
                return Optional.empty();
            }
        }
        final Set<DecreasingLoop> allLoops = new LinkedHashSet<>();
        loopsPerBranch.forEach(allLoops::addAll);
        if (!DecreasingLoopUtil.haveCompatibleSubstitutions(allLoops)) {
            return Optional.empty();
        }
        final ComplexityValue bound = cmp == 0 ? ComplexityValue.linear() : ComplexityValue.exponential();
        return Optional.of(new PTRSDecreasingLoopProof(bound, rule, allLoops));

    }

    /**
     * Figure out complexity for a rule in the deterministic case. Algorithm same as in CpxTrsDecreasingLoopProcessor.
     * @param rule the analyzed rewrite sequence lhs -> {1:rhs}, stored in the proof
     * @param lhs the lhs of rule
     * @param rhs the only term in the rhs of rule
     * @param aborter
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
     * Selects the non-decreasing loops of one branch that may be counted as separate copies.
     * Only the positions have to be independent: a non-decreasing loop reproduces an instance of the
     * lhs, and every instance of the lhs can again be rewritten with the same rewrite sequence, so no
     * compatibility of the substitutions is needed.
     *
     * @param loops all loops found in one branch
     * @return all non-decreasing loops if their positions are independent, otherwise only the first one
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
     * Makes the lhs of rule linear by renaming repeated variable occurrences apart, as in
     * CpxTrsDecreasingLoopProcessor. The same substitution is applied to the rhs.
     *
     * @param rule the rewrite sequence to linearize
     * @param renamingCentral provides the fresh variables
     * @return rule itself if its lhs is already linear, otherwise the linearized rule
     */
    private static ProbabilisticRule linearize(final ProbabilisticRule rule, final RenamingCentral renamingCentral) {
        final TRSFunctionApplication lhs = rule.getLeft();
        if (lhs.isLinear()) {
            return rule;
        }
        final Substitution sigma = DecreasingLoopUtil.linearizingSubstitution(lhs, renamingCentral);
        return PTRSRuleUtil.applySubstitution(rule, sigma);
    }


    // ================================================================================
    // Proof
    // ================================================================================

    public static class PTRSDecreasingLoopProof extends Proof.DefaultProof {

        private final ComplexityValue lowerBound;
        private final ProbabilisticRule rule;
        private final Set<DecreasingLoop> loops;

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

        public ComplexityValue getLowerBound() {
            return lowerBound;
        }
    }

    // ================================================================================
    // Arguments
    // ================================================================================

    public static class Arguments {

        /**
         * Maximal depth of the narrowing tree (the paper uses 20).
         */
        public int maxDepth = 20;

        /**
         * Maximal number of terms in the narrowing tree (the paper uses 100).
         */
        public int maxTerms = 100;
    }
}
