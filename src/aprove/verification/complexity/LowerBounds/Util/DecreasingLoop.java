package aprove.verification.complexity.LowerBounds.Util;

import aprove.prooftree.Export.Utility.Export_Util;
import aprove.prooftree.Export.Utility.Exportable;
import aprove.verification.dpframework.BasicStructures.Position;
import aprove.verification.dpframework.BasicStructures.TRSFunctionApplication;
import aprove.verification.dpframework.BasicStructures.TRSSubstitution;
import aprove.verification.dpframework.BasicStructures.TRSTerm;

public class DecreasingLoop implements Exportable {
    private final TRSFunctionApplication lhs;
    private final TRSTerm abstractedLhs;
    private final TRSFunctionApplication rhs;
    private final Position pi;

    public DecreasingLoop(TRSFunctionApplication lhs, TRSTerm abstractedLhs, TRSFunctionApplication rhs, Position pi) {
        super();
        this.lhs = lhs;
        this.abstractedLhs = abstractedLhs;
        this.rhs = rhs;
        this.pi = pi;
    }

    public TRSFunctionApplication getLhs() {
        return this.lhs;
    }

    public TRSTerm getAbstractedLhs() {
        return this.abstractedLhs;
    }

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

    public TRSSubstitution sigma() {
        return this.abstractedLhs.getMatcher(this.rhs.getSubterm(this.pi));
    }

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