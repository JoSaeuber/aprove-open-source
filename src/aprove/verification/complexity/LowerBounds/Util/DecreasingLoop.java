package aprove.verification.complexity.LowerBounds.Util;

import aprove.prooftree.Export.Utility.Export_Util;
import aprove.prooftree.Export.Utility.Exportable;
import aprove.verification.dpframework.BasicStructures.Position;
import aprove.verification.dpframework.BasicStructures.TRSFunctionApplication;
import aprove.verification.dpframework.BasicStructures.TRSSubstitution;
import aprove.verification.dpframework.BasicStructures.TRSTerm;

/**
 * A decreasing loop of a rewrite sequence lhs ->+ rhs: the subterm of rhs at position pi is an instance
 * of the abstracted lhs, which results from lhs by replacing some subterms by variables.
 *
 * @see DecreasingLoopUtil#findDecreasingLoop
 */
public class DecreasingLoop implements Exportable {
    private final TRSFunctionApplication lhs;
    private final TRSTerm abstractedLhs;
    private final TRSFunctionApplication rhs;
    private final Position pi;

    /**
     * @param lhs the linear left-hand side of the rewrite sequence
     * @param abstractedLhs the abstracted lhs, see {@link DecreasingLoopUtil#abstractLhs}
     * @param rhs the right-hand side of the rewrite sequence
     * @param pi a position of rhs whose subterm is matched by abstractedLhs
     */
    public DecreasingLoop(TRSFunctionApplication lhs, TRSTerm abstractedLhs, TRSFunctionApplication rhs, Position pi) {
        super();
        this.lhs = lhs;
        this.abstractedLhs = abstractedLhs;
        this.rhs = rhs;
        this.pi = pi;
    }

    /**
     * @return the left-hand side of the rewrite sequence
     */
    public TRSFunctionApplication getLhs() {
        return this.lhs;
    }

    /**
     * @return the lhs where the abstracted subterms are replaced by variables
     */
    public TRSTerm getAbstractedLhs() {
        return this.abstractedLhs;
    }

    /**
     * @return the right-hand side of the rewrite sequence
     */
    public TRSFunctionApplication getRhs() {
        return this.rhs;
    }

    /**
     * @return the position of the rhs's subterm that is matched by the abstracted lhs
     */
    public Position getPi() {
        return this.pi;
    }

    /**
     * @return true iff no position was abstracted -> we have an ordinary loop
     */
    public boolean isNonDecreasing() {
        return this.abstractedLhs.equals(this.lhs);
    }

    /**
     * @return the result substitution, i.e., the matcher from the abstracted lhs to the subterm of rhs at position pi
     */
    public TRSSubstitution sigma() {
        return this.abstractedLhs.getMatcher(this.rhs.getSubterm(this.pi));
    }

    /**
     * @return the pumping substitution, i.e., the matcher from the abstracted lhs to lhs
     */
    public TRSSubstitution theta() {
        return this.abstractedLhs.getMatcher(this.lhs);
    }



    @Override
    public String export(Export_Util eu) {
        String res = eu.escape("The rewrite sequence") + eu.newline();
        res += eu.export(this.lhs) + eu.appSpace()
                + eu.rightarrow()
                + eu.sup(eu.escape("+"))
                + eu.appSpace()
                + this.rhs.export(eu)
                + eu.newline();
        res += eu.escape("gives rise to a decreasing loop by considering the right hand sides subterm at position ")
                + this.pi.export(eu) + eu.escape(".") + eu.newline();
        res += eu.escape("The pumping substitution is ") + this.theta().export(eu) + eu.escape(".") + eu.newline();
        res += eu.escape("The result substitution is ") + this.sigma().export(eu) + eu.escape(".") + eu.newline();
        return res;
    }

}