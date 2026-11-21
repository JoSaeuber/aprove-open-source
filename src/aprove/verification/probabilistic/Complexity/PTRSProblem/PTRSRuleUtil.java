package aprove.verification.probabilistic.Complexity.PTRSProblem;

import java.util.*;

import org.apache.commons.math3.fraction.BigFraction;

import aprove.verification.dpframework.BasicStructures.*;
import aprove.verification.oldframework.BasicStructures.Substitution;
import aprove.verification.oldframework.Utility.GenericStructures.HashMultiSet;
import aprove.verification.oldframework.Utility.GenericStructures.Pair;
import aprove.verification.probabilistic.BasicStructures.MultiDistribution;
import aprove.verification.probabilistic.BasicStructures.ProbabilisticRule;

/**
 * Small helpers for probabilistic rules that are needed by the decreasing loop analysis of PTRSs.
 */
public final class PTRSRuleUtil {

    private PTRSRuleUtil() {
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
