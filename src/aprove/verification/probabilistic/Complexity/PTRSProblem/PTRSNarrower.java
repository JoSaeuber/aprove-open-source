package aprove.verification.probabilistic.Complexity.PTRSProblem;

import java.util.*;

import org.apache.commons.math3.fraction.BigFraction;

import aprove.strategies.Abortions.Abortion;
import aprove.verification.complexity.LowerBounds.Util.InnerMostPositionComparator;
import aprove.verification.complexity.LowerBounds.Util.Renaming.RenamingCentral;
import aprove.verification.dpframework.BasicStructures.*;
import aprove.verification.oldframework.Utility.GenericStructures.HashMultiSet;
import aprove.verification.oldframework.Utility.GenericStructures.Pair;
import aprove.verification.probabilistic.BasicStructures.MultiDistribution;
import aprove.verification.probabilistic.BasicStructures.ProbabilisticRule;
import immutables.ImmutableCreator;

/**
 * Narrowing for probabilistic rules. This is the probabilistic counterpart of
 * {@link aprove.verification.complexity.LowerBounds.SimpleNarrower}.
 *
 * A rewrite sequence is represented by a probabilistic rule l -> {p_1:r_1, ..., p_k:r_k}.
 * Narrowing extends one branch r_i and keeps the whole distribution: for a non-variable
 * position pi of r_i, a rule l' -> {q_1:s_1, ..., q_m:s_m} that is variable-disjoint from the
 * sequence and sigma = mgu(r_i|_pi, l'), the narrowed sequence is
 *
 * <pre>
 * l.sigma -> { p_j : r_j.sigma                                     (j != i),
 *              p_i*q_1 : r_i[s_1]_pi.sigma, ..., p_i*q_m : r_i[s_m]_pi.sigma }
 * </pre>
 *
 * If r_i occurs several times in the multi-distribution, only one copy is narrowed and the
 * other copies are kept like any other branch.
 *
 * For innermost rewriting, the same approximation as in SimpleNarrower is used: positions are
 * visited innermost first, and a position above an already narrowed position is skipped.
 */
public final class PTRSNarrower {

    private PTRSNarrower() {
    }

    /**
     * Computes all one-step narrowings of the given rewrite sequences.
     *
     * @param rules the rules of the PTRS that may be applied
     * @param toNarrow the rewrite sequences to extend
     * @param innermost whether the PTRS uses an innermost strategy
     * @param aborter checked once per visited position
     * @return all rewrite sequences obtained by one narrowing step
     */
    public static Set<ProbabilisticRule> narrow(final Set<ProbabilisticRule> rules,
                                                final Set<ProbabilisticRule> toNarrow,
                                                final boolean innermost,
                                                final Abortion aborter) {
        final Set<ProbabilisticRule> res = new LinkedHashSet<>();
        for (final ProbabilisticRule sequence : toNarrow) {
            final RenamingCentral renamingCentral = RenamingCentral.create(sequence.getVariables());
            final List<ProbabilisticRule> renamedRules = new ArrayList<>(rules.size());
            for (final ProbabilisticRule rule : rules) {
                renamedRules.add(PTRSNarrower.renameApart(rule, renamingCentral));
            }
            // the keys are the distinct (term, probability) pairs, so each branch is narrowed only once
            for (final Pair<TRSTerm, BigFraction> branch : sequence.getRight().getProbabilityMapping().keySet()) {
                res.addAll(PTRSNarrower.narrowBranch(sequence, branch, renamedRules, innermost, aborter));
            }
        }
        return res;
    }

    /**
     * Computes all narrowings of sequence that extend the given branch.
     *
     * @param sequence the rewrite sequence l -> {p_1:r_1, ..., p_k:r_k}
     * @param branch the pair (r_i, p_i) that is extended
     * @param renamedRules the rules of the PTRS, variable-disjoint from sequence
     * @param innermost whether positions above an already narrowed position are skipped
     * @param aborter checked once per visited position
     * @return the narrowed rewrite sequences
     */
    private static Set<ProbabilisticRule> narrowBranch(final ProbabilisticRule sequence,
                                                       final Pair<TRSTerm, BigFraction> branch,
                                                       final List<ProbabilisticRule> renamedRules,
                                                       final boolean innermost,
                                                       final Abortion aborter) {
        final Set<ProbabilisticRule> res = new LinkedHashSet<>();
        final TRSTerm branchTerm = branch.getKey();
        final Set<Position> positions = new TreeSet<>(new InnerMostPositionComparator());
        positions.addAll(branchTerm.getPositions());

        final Set<Position> narrowedPositions = new LinkedHashSet<>();
        OUTER: for (final Position pi : positions) {
            aborter.checkAbortion();
            if (innermost) {
                for (final Position tau : narrowedPositions) {
                    if (pi.isPrefixOf(tau)) {
                        continue OUTER;
                    }
                }
            }

            final TRSTerm subterm = branchTerm.getSubterm(pi);
            if (subterm.isVariable()) {
                continue;
            }
            for (final ProbabilisticRule rule : renamedRules) {
                final TRSSubstitution unifier = subterm.getMGU(rule.getLeft());
                if (unifier != null) {
                    narrowedPositions.add(pi);
                    res.add(PTRSNarrower.narrowAt(sequence, branch, pi, rule, unifier));
                }
            }
        }
        return res;
    }

    /**
     * Performs a single narrowing step as described in the class comment.
     *
     * @param sequence the rewrite sequence l -> {p_1:r_1, ..., p_k:r_k}
     * @param branch the pair (r_i, p_i) that is extended, one of its copies is replaced
     * @param pi a non-variable position of r_i
     * @param rule the applied rule l' -> {q_1:s_1, ..., q_m:s_m}, variable-disjoint from sequence
     * @param unifier the mgu of r_i|_pi and l'
     * @return the narrowed rewrite sequence
     */
    private static ProbabilisticRule narrowAt(final ProbabilisticRule sequence,
                                              final Pair<TRSTerm, BigFraction> branch,
                                              final Position pi,
                                              final ProbabilisticRule rule,
                                              final TRSSubstitution unifier) {
        // all branches except the narrowed copy only get the unifier applied
        final HashMultiSet<Pair<TRSTerm, BigFraction>> otherBranches =
            new HashMultiSet<>(sequence.getRight().getProbabilityMapping());
        otherBranches.removeOne(branch);

        final HashMultiSet<Pair<TRSTerm, BigFraction>> newRhs = new HashMultiSet<>();
        for (final Map.Entry<Pair<TRSTerm, BigFraction>, Integer> e : otherBranches.entrySet()) {
            newRhs.add(new Pair<>(e.getKey().getKey().applySubstitution(unifier), e.getKey().getValue()), e.getValue());
        }

        // the narrowed copy is split according to the rhs of the applied rule
        final TRSTerm branchTerm = branch.getKey();
        final BigFraction branchProb = branch.getValue();
        for (final Map.Entry<Pair<TRSTerm, BigFraction>, Integer> outcome : rule.getRight().getProbabilityMapping().entrySet()) {
            final TRSTerm narrowed = branchTerm.replaceAt(pi, outcome.getKey().getKey()).applySubstitution(unifier);
            newRhs.add(new Pair<>(narrowed, branchProb.multiply(outcome.getKey().getValue())), outcome.getValue());
        }
        return ProbabilisticRule.create(sequence.getLeft().applySubstitution(unifier), MultiDistribution.create(newRhs));
    }

    /**
     * Renames all variables of rule to fresh ones.
     *
     * @param rule the rule to rename
     * @param renamingCentral provides fresh variables, created with the variables of the
     *        sequence that is narrowed as locked names
     * @return a variant of rule whose variables are disjoint from the locked names
     */
    private static ProbabilisticRule renameApart(final ProbabilisticRule rule, final RenamingCentral renamingCentral) {
        final Map<TRSVariable, TRSTerm> renaming = new LinkedHashMap<>();
        for (final TRSVariable v : rule.getVariables()) {
            renaming.put(v, renamingCentral.renameVariable(v));
        }
        return PTRSRuleUtil.applySubstitution(rule, TRSSubstitution.create(ImmutableCreator.create(renaming)));
    }
}
