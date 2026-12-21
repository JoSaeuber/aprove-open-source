package aprove.verification.probabilistic.Complexity.PTRSProblem;

import java.util.*;

import org.apache.commons.math3.fraction.BigFraction;

import aprove.strategies.Abortions.Abortion;
import aprove.verification.complexity.LowerBounds.Util.InnerMostPositionComparator;
import aprove.verification.complexity.LowerBounds.Util.Renaming.RenamingCentral;
import aprove.verification.dpframework.BasicStructures.*;
import aprove.verification.oldframework.BasicStructures.Substitution;
import aprove.verification.oldframework.Utility.GenericStructures.HashMultiSet;
import aprove.verification.oldframework.Utility.GenericStructures.Pair;
import aprove.verification.probabilistic.BasicStructures.MultiDistribution;
import aprove.verification.probabilistic.BasicStructures.ProbabilisticRule;
import immutables.ImmutableCreator;

/**
 * Narrowing for probabilistic rules.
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
     * Performs a single narrowing step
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
     * Checks whether an instance of lhs may contain a redex strictly below the root that does not lie
     * inside the instantiated variables, i.e., whether a proper non-variable subterm of lhs unifies with
     * the (renamed) lhs of a rule.
     *
     * If this is not the case, all redexes of an instance l.delta below the root lie in some delta(x).
     * Innermost rewriting evaluates them first, and as l is linear, the result is again an instance of l
     * whose arguments are normal forms, so the root step is an innermost step. Otherwise, the root step
     * may never be allowed, e.g., for f(h(x)) with a rule h(x) -> a.
     *
     * @param lhs the lhs of a rewrite sequence
     * @param rules the rules of the PTRS
     * @return true iff some proper non-variable subterm of lhs unifies with the lhs of a rule
     */
    public static boolean mayHaveRedexBelowRoot(final TRSFunctionApplication lhs, final Set<ProbabilisticRule> rules) {
        final RenamingCentral renamingCentral = RenamingCentral.create(lhs.getVariables());
        final List<TRSFunctionApplication> renamedLhss = new ArrayList<>(rules.size());
        for (final ProbabilisticRule rule : rules) {
            renamedLhss.add(PTRSNarrower.renameApart(rule, renamingCentral).getLeft());
        }
        for (final Position pi : lhs.getPositions()) {
            if (pi.isEmptyPosition()) {
                continue;
            }
            final TRSTerm subterm = lhs.getSubterm(pi);
            if (subterm.isVariable()) {
                continue;
            }
            for (final TRSFunctionApplication ruleLhs : renamedLhss) {
                if (subterm.getMGU(ruleLhs) != null) {
                    return true;
                }
            }
        }
        return false;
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
        return PTRSNarrower.applySubstitution(rule, TRSSubstitution.create(ImmutableCreator.create(renaming)));
    }

    /**
     * Applies sigma to the lhs and to every term of the rhs of rule.
     * Probabilities and multiplicities are kept. Terms that become equal under sigma and have
     * the same probability are merged in the multiset.
     *
     * @param rule the rule l -> {p_1:r_1, ..., p_k:r_k}
     * @param sigma the substitution to apply
     * @return the rule l.sigma -> {p_1:r_1.sigma, ..., p_k:r_k.sigma}
     */
    public static ProbabilisticRule applySubstitution(final ProbabilisticRule rule, final Substitution sigma) {
        final TRSFunctionApplication lhs = rule.getLeft().applySubstitution(sigma);
        final HashMultiSet<Pair<TRSTerm, BigFraction>> rhs = new HashMultiSet<>();
        for (final Map.Entry<Pair<TRSTerm, BigFraction>, Integer> e : rule.getRight().getProbabilityMapping().entrySet()) {
            rhs.add(new Pair<>(e.getKey().getKey().applySubstitution(sigma), e.getKey().getValue()), e.getValue());
        }
        return ProbabilisticRule.create(lhs, new MultiDistribution<>(rhs));
    }
}
