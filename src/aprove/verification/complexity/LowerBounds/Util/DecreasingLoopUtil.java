package aprove.verification.complexity.LowerBounds.Util;

import java.util.*;
import java.util.Map.*;
import java.util.stream.*;

import aprove.verification.complexity.LowerBounds.Util.Renaming.*;
import aprove.verification.dpframework.BasicStructures.*;
import aprove.verification.dpframework.Utility.NonLoop.*;
import aprove.verification.oldframework.BasicStructures.*;
import aprove.verification.oldframework.Utility.*;
import aprove.verification.oldframework.Utility.GenericStructures.*;
import immutables.*;


/**
 * Helper methods to find decreasing loops and to check their compatibility. They are shared by the
 * decreasing loop processors for TRSs and PTRSs.
 */
public final class DecreasingLoopUtil {

    // ================================================================================
    // Preprocessing
    // ================================================================================

    /**
     * @return true iff no argument of t contains a symbol of definedSymbols
     */
    public static boolean isBasic(TRSFunctionApplication t, final Set<FunctionSymbol> definedSymbols) {
        for (TRSTerm argument : t.getArguments()) {
            Set<FunctionSymbol> defSymbolsInArgument = new LinkedHashSet<>(argument.getFunctionSymbols());
            defSymbolsInArgument.retainAll(definedSymbols);
            if(!defSymbolsInArgument.isEmpty()) {
                return false;
            }
        }
        return true;
    }


    /**
     * @return substitution mapping each non-linear variable of lhs to a fresh constant
     */
    public static TRSSubstitution linearizingSubstitution(final TRSFunctionApplication lhs, final RenamingCentral renamingCentral) {
        final Map<TRSVariable, Integer> varCount = lhs.getVariableCount();
        final Map<TRSVariable, TRSTerm> replacementMap = new LinkedHashMap<>();
        for (Entry<TRSVariable, Integer> e: varCount.entrySet()) {
            if (e.getValue() > 1) {
                TRSVariable x = e.getKey();
                replacementMap.put(x, TRSTerm.createFunctionApplication(renamingCentral.freshSymbol(x.getName(), 0)));
            }
        }
        return TRSSubstitution.create(ImmutableCreator.create(replacementMap));
    }

    // ================================================================================
    // Decreasing Loop Detection
    // ================================================================================


    /**
     * checks whether lhs ->+ rhs is a decreasing loop w.r.t. the subterm of rhs at position pi
     * @param lhs left-hand side
     * @param rhs right-hand side
     * @param pi position
     * @return the decreasing loop, or empty if the abstracted lhs does not match rhs at position pi
     */
    public static Optional<DecreasingLoop> findDecreasingLoop(final TRSFunctionApplication lhs, final TRSFunctionApplication rhs, final Position pi) {
        final TRSTerm subterm = rhs.getSubterm(pi);
        if (subterm.isVariable()) {
            return Optional.empty();
        }
        final TRSTerm abstractedLhs = abstractLhs(lhs, (TRSFunctionApplication) subterm);
        if (abstractedLhs.getMatcher(subterm) == null) {
            return Optional.empty();
        }
        return Optional.of(new DecreasingLoop(lhs, abstractedLhs, rhs, pi));
    }

    /**
     * Computes the abstracted left-hand side l': for every variable x of subterm that occurs at a position xi
     * in subterm strictly above its position in lhs, the subterm lhs|xi is replaced by x. The abstracted
     * positions are pairwise independent. For each variable, the first suitable occurrence is used.
     *
     * @param lhs a linear left-hand side
     * @param subterm the subterm r' of the right-hand side
     * @return the abstracted left-hand side l', or lhs itself if nothing is abstracted
     */
    public static TRSTerm abstractLhs(final TRSFunctionApplication lhs, final TRSFunctionApplication subterm) {
        final Map<TRSVariable, Position> lhsVarPositions = new LinkedHashMap<>();
        for (final Entry<TRSVariable,List<Position>> e: lhs.getVariablePositions().entrySet()) {
            lhsVarPositions.put(e.getKey(), e.getValue().getFirst());
        }

        final Map<TRSVariable, List<Position>> varPositions = subterm.getVariablePositions();
        final Set<Position> abstractedPositions = new LinkedHashSet<>();
        TRSTerm abstractedLhs = lhs;
        for (final TRSVariable x : subterm.getVariables()) {
            final Position lhsPositionOfX = lhsVarPositions.get(x);
            for (final Position rhsPositionOfX : varPositions.get(x)) {
                final Set<Position> allPositions = new LinkedHashSet<>(abstractedPositions);
                allPositions.add(rhsPositionOfX);
                if (!rhsPositionOfX.equals(lhsPositionOfX) && rhsPositionOfX.isPrefixOf(lhsPositionOfX)
                        && areIndependent(allPositions)) {
                    abstractedPositions.add(rhsPositionOfX);
                    abstractedLhs = abstractedLhs.replaceAt(rhsPositionOfX, x);
                    break;
                }
            }
        }
        return abstractedLhs;
    }



    // ================================================================================
    // Compatibility
    // ================================================================================

    /**
     * @return true iff the given decreasing loops (resulting from the same rewrite sequence) are compatible, i.e., their
     *         pumping substitutions commute, their positions are independent, and their result substitutions do not
     *         interfere with the pumping substitutions
     */
    public static boolean areCompatible(final Collection<DecreasingLoop> decreasingLoops) {
        final Set<Position> positions = decreasingLoops.stream().map(DecreasingLoop::getPi).collect(Collectors.toSet());
        return areIndependent(positions) && haveCompatibleSubstitutions(decreasingLoops);
    }

    /**
     * The part of {@link #areCompatible(Collection)} that does not depend on the positions of the loops.
     * This allows checking loops that do not lie in the same term, e.g., loops in different branches
     * of a probabilistic rule, whose positions need not be independent of each other.
     *
     * @return true iff the pumping substitutions of the given decreasing loops commute pairwise and their
     *         result substitutions do not interfere with the pumping substitutions
     */
    public static boolean haveCompatibleSubstitutions(final Collection<DecreasingLoop> decreasingLoops) {
        final Set<TRSSubstitution> thetas = decreasingLoops.stream().map(DecreasingLoop::theta).collect(Collectors.toSet());
        assert !thetas.contains(null);
        if (!commute(thetas)) {
            return false;
        }
        final Set<TRSSubstitution> sigmas = decreasingLoops.stream().map(DecreasingLoop::sigma).collect(Collectors.toSet());
        assert !sigmas.contains(null);
        for (final TRSSubstitution sigma : sigmas) {
            if (!doesNotInterfere(sigma, thetas)) {
                return false;
            }
        }
        return true;
    }

    /**
     * The condition of {@link #haveCompatibleSubstitutions(Collection)} for a single result substitution.
     * It depends on the whole set of pumping substitutions, not only on pairs of them, since it refers to
     * the union of their domains.
     *
     * @param sigma a result substitution
     * @param thetas the pumping substitutions of all loops that are used together
     * @return true iff the domain of sigma contains no variable of the codomains of thetas and no term in the
     *         codomain of sigma contains more than one variable of the domains of thetas
     */
    public static boolean doesNotInterfere(final TRSSubstitution sigma, final Collection<TRSSubstitution> thetas) {
        final Set<TRSVariable> varsInDomain = thetas.stream().flatMap(theta -> theta.getDomain().stream()).collect(Collectors.toSet());
        final Set<TRSVariable> varsInCodomain = thetas.stream().flatMap(theta -> theta.getVariablesInCodomain().stream()).collect(Collectors.toSet());
        if (!Collection_Util.areDisjoint(sigma.getDomain(), varsInCodomain)) {
            return false;
        }
        for (final TRSTerm t : sigma.getCodomain()) {
            final Set<TRSVariable> intersection = Collection_Util.intersection(t.getVariables(), varsInDomain);
            if (intersection.size() > 1) {
                return false;
            }
        }
        return true;
    }

    /**
     * @return true iff all given substitutions commute pairwise
     */
    public static boolean commute(final Set<TRSSubstitution> substitutions) {
        for (final Pair<TRSSubstitution, TRSSubstitution> p : Collection_Util.getPairs(substitutions)) {
            if (!Utils.commutative(p.x, p.y)) {
                return false;
            }
        }
        return true;
    }

    /**
     * @return true iff all given positions are pairwise independent (parallel)
     */
    public static boolean areIndependent(final Set<Position> positions) {
        for (final Pair<Position, Position> p : Collection_Util.getPairs(positions)) {
            if (!p.x.isIndependent(p.y)) {
                return false;
            }
        }
        return true;
    }


}
