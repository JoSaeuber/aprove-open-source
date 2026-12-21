package aprove.verification.probabilistic.Complexity.PTRSProblem;

import static java.util.stream.Collectors.*;

import java.util.*;

import aprove.*;
import aprove.prooftree.Export.ProofPurposeDescriptors.*;
import aprove.prooftree.Export.Utility.*;
import aprove.prooftree.Obligations.*;
import aprove.strategies.Abortions.*;
import aprove.verification.complexity.LowerBounds.Util.*;
import aprove.verification.dpframework.BasicStructures.*;
import aprove.verification.oldframework.BasicStructures.*;
import aprove.verification.probabilistic.BasicStructures.*;
import aprove.verification.probabilistic.Complexity.PTRSProblem.Processors.PTRS_Cpx_Processor;

/**
 * State of the decreasing loop analysis of a PTRS. It contains the rewrite sequences that have to be
 * analyzed next and those that were already analyzed. Instances are not modified, every narrowing step
 * creates a new problem.
 */
public class PTRS_Cpx_DecreasingLoopProblem extends DefaultBasicObligation {

    // the analyzed PTRS
    private final PTRS_Cpx_Problem ptrs;
    // the rewrite sequences that have to be analyzed next
    private final Set<ProbabilisticRule> todo;
    // all rewrite sequences that have been analyzed before todo
    private final Set<ProbabilisticRule> analyzed;
    // the number of narrowing steps performed so far
    private final int depth;

    /**
     * @param ptrs the analyzed PTRS
     * @param todo the rewrite sequences that have to be analyzed next
     * @param analyzed the rewrite sequences that were analyzed before todo
     * @param depth the number of narrowing steps performed so far
     */
    private PTRS_Cpx_DecreasingLoopProblem(final PTRS_Cpx_Problem ptrs,
                                           final Set<ProbabilisticRule> todo,
                                           final Set<ProbabilisticRule> analyzed,
                                           final int depth) {
        this.ptrs = ptrs;
        this.todo = Collections.unmodifiableSet(todo);
        this.analyzed = Collections.unmodifiableSet(analyzed);
        this.depth = depth;
    }

    /**
     * Creates the problem the analysis starts with, where the rewrite sequences are the rules of the PTRS.
     *
     * @param ptrs the PTRS to analyze
     * @return the problem before the first narrowing step
     */
    public static PTRS_Cpx_DecreasingLoopProblem initial(final PTRS_Cpx_Problem ptrs) {
        return new PTRS_Cpx_DecreasingLoopProblem(ptrs, filterStartRules(ptrs, ptrs.getPR()),
                Collections.emptySet(), 0);
    }


    /**
     * For runtime complexity, only rules with a basic lhs are relevant. Narrowing only
     * instantiates the lhs, so a rule with a non-basic lhs can never become relevant again.
     *
     * @param ptrs the analyzed PTRS
     * @param rules the rules or rewrite sequences to filter
     * @return all rules if ptrs is not restricted to basic start terms, otherwise those with a basic lhs
     */
    private static Set<ProbabilisticRule> filterStartRules(final PTRS_Cpx_Problem ptrs,
                                                           final Set<ProbabilisticRule> rules) {
        if (!ptrs.isBasic()) {
            return new LinkedHashSet<>(rules);
        }
        return rules.stream()
                .filter(r -> DecreasingLoopUtil.isBasic(r.getLeft(), ptrs.getDefSymbolsOfR()))
                .collect(toCollection(LinkedHashSet::new));
    }

    /**
     * Extends all rewrite sequences in todo by one narrowing step. Sequences that were already analyzed
     * are dropped, where sequences that only differ in their variable names are considered equal.
     *
     * @param aborter checked during narrowing
     * @return the problem for the narrowed sequences, its todo is empty if there are no new ones
     */
    public PTRS_Cpx_DecreasingLoopProblem narrow(final Abortion aborter) {
        final Set<ProbabilisticRule> newAnalyzed = new LinkedHashSet<>(this.analyzed);
        newAnalyzed.addAll(this.todo);

        final Set<ProbabilisticRule> narrowed = PTRSNarrower.narrow(this.ptrs.getPR(), this.todo, this.ptrs.isInnermost(), aborter);

        final Set<ProbabilisticRule> newTodo =  filterStartRules(this.ptrs, narrowed);
        newTodo.removeAll(newAnalyzed);
        return new PTRS_Cpx_DecreasingLoopProblem(this.ptrs, newTodo, newAnalyzed, depth + 1);
    }

    /**
     * The analyzed PTRS.
     */
    public PTRS_Cpx_Problem getPtrs() {
        return this.ptrs;
    }

    /**
     * The rewrite sequences that have to be analyzed next.
     */
    public Set<ProbabilisticRule> getTodo() {
        return this.todo;
    }

    /**
     * The number of narrowing steps that led to the current todo.
     */
    public int getDepth() {
        return this.depth;
    }


    /**
     * All names used in the PTRS or in the current rewrite sequences, so that fresh
     * variables can be created without clashes.
     */
    public Set<HasName> getUsedNames() {
        final Set<HasName> res = new LinkedHashSet<>();
        res.addAll(this.ptrs.getVariables());
        res.addAll(this.ptrs.getSignature());
        for (final ProbabilisticRule r : this.todo) {
            res.addAll(r.getVariables());
        }
        return res;
    }

    @Override
    public String getStrategyName() {
        return "cpx_ptrs_decreasing_loop";
    }

    @Override
    public ProofPurposeDescriptor getProofPurposeDescriptor() {
        return this.ptrs.getProofPurposeDescriptor();
    }

    @Override
    public String export(Export_Util eu) {
        final StringBuilder s = new StringBuilder();
        s.append(eu.export("Analyzing the following PTRS for decreasing loops:"));
        s.append(eu.paragraph());
        s.append(this.ptrs.export(eu));
        return s.toString();
    }
}