package aprove.verification.complexity.LowerBounds;

import java.util.*;
import java.util.Map.*;
import java.util.stream.*;

import aprove.cli.*;
import aprove.prooftree.Export.Utility.*;
import aprove.prooftree.Obligations.*;
import aprove.prooftree.Obligations.Junctors.*;
import aprove.prooftree.Proofs.Proof.*;
import aprove.runtime.*;
import aprove.strategies.Abortions.*;
import aprove.strategies.ExecutableStrategies.*;
import aprove.verification.complexity.Implications.*;
import aprove.verification.complexity.LowerBounds.BasicStructures.*;
import aprove.verification.complexity.LowerBounds.BasicStructures.Rule;
import aprove.verification.complexity.LowerBounds.Util.DecreasingLoop;
import aprove.verification.complexity.LowerBounds.Util.DecreasingLoopUtil;
import aprove.verification.complexity.LowerBounds.Util.Renaming.*;
import aprove.verification.complexity.TruthValue.*;
import aprove.verification.dpframework.*;
import aprove.verification.dpframework.BasicStructures.*;
import aprove.verification.dpframework.Processor.*;
import aprove.verification.dpframework.Utility.NonLoop.*;
import aprove.verification.oldframework.BasicStructures.*;
import aprove.verification.oldframework.Logic.*;
import aprove.verification.oldframework.Utility.*;
import aprove.verification.oldframework.Utility.GenericStructures.*;
import immutables.*;

public class CpxTrsDecreasingLoopProcessor extends ProcessorSkeleton {

    @SuppressWarnings("serial")
    private class ExponentialLowerBoundException extends Exception {

        DecreasingLoopProof proof;

        ExponentialLowerBoundException(DecreasingLoopProof proof) {
            this.proof = proof;
        }
    }

    @SuppressWarnings("serial")
    private class InfiniteLowerBoundException extends Exception {

        InfiniteLowerBoundProof proof;

        InfiniteLowerBoundException(InfiniteLowerBoundProof proof) {
            this.proof = proof;
        }
    }

    private class Worker {

        private Abortion aborter;
        private DecreasingLoopProblem cpxTrs;
        private Map<Rule, DecreasingLoopProof> proved = new LinkedHashMap<>();

        public Worker(DecreasingLoopProblem cpxTrs, Abortion aborter) {
            this.aborter = aborter;
            this.cpxTrs = cpxTrs;
        }

        public Result process() {
            Optional<Result> res = processObligation();
            while (!res.isPresent()) {
                cpxTrs = cpxTrs.narrow(aborter);
                res = processObligation();
            }
            return res.get();
        }

        public Optional<Result> processObligation() {
            RenamingCentral renamingCentral = RenamingCentral.create(cpxTrs.getUsedNames());
            Set<Rule> done = new LinkedHashSet<>();
            Set<Rule> todo = cpxTrs.getTodo();
            for (Rule toAnalyze: todo) {
                done.add(toAnalyze);
                Rule linearToAnalyze;
                TRSFunctionApplication lhs = toAnalyze.getLeft();
                if (lhs.isLinear()) {
                    linearToAnalyze = toAnalyze;
                } else {
                    Substitution sigma = DecreasingLoopUtil.linearizingSubstitution(lhs, renamingCentral);
                    lhs = lhs.applySubstitution(sigma);
                    TRSTerm rhs = toAnalyze.getRight().applySubstitution(sigma);
                    linearToAnalyze = new Rule(lhs, rhs);
                }
                aborter.checkAbortion();
                try {
                    if (!linearToAnalyze.getRight().isVariable()) {
                        new RuleWorker(linearToAnalyze.getLeft(), (TRSFunctionApplication) linearToAnalyze.getRight()).analyze();
                        Optional<Result> res = getResult(done);
                        if (res.isPresent()) {
                            return res;
                        }
                    }
                } catch (ExponentialLowerBoundException e) {
                    return Optional.of(ResultFactory.provedWithValue(ComplexityYNM.createLower(e.proof.complexity()), e.proof));
                } catch (InfiniteLowerBoundException e) {
                    return Optional.of(ResultFactory.provedWithValue(ComplexityYNM.createLower(ComplexityValue.infinite()), e.proof));
                }
            }
            return Optional.empty();
        }

        boolean isBasic(TRSFunctionApplication t) {
            return DecreasingLoopUtil.isBasic(t, cpxTrs.getDefinedSymbols());
        }

        private Optional<Result> getResult(Set<Rule> analyzed) {
            if (this.proved.isEmpty()) {
                return Optional.empty();
            } else {
                DecreasingLoopProof proof = this.proved.values().iterator().next();
                ComplexityValue newLowerBound = proof.complexity();
                TruthValue tv = cpxTrs.getTrs().getTruthValue();
                if (tv instanceof ComplexityYNM) {
                    ComplexityValue oldLowerBound = ((ComplexityYNM) tv).getLowerBound();
                    if (oldLowerBound.compareTo(newLowerBound) >= 0) {
                        return Optional.empty();
                    }
                }
                List<BasicObligation> todo = new ArrayList<>();
                todo.add(new ProvenLowerBound(cpxTrs.getTrs(), newLowerBound));
                todo.add(cpxTrs.nextObligation(analyzed));
                return Optional.of(ResultFactory.provedWithJunctor(todo, Junctors.BEST, LowerBound.create(), proof));
            }
        }

        private class RuleWorker {

            TRSFunctionApplication lhs;
            TRSFunctionApplication rhs;
            Set<DecreasingLoop> decreasingLoops = new LinkedHashSet<>();

            RuleWorker(TRSFunctionApplication lhs, TRSFunctionApplication rhs) {
                this.lhs = lhs;
                this.rhs = rhs;
            }

            void analyze() throws ExponentialLowerBoundException, InfiniteLowerBoundException {
                if (cpxTrs.isDerivational() || isBasic(this.lhs)) {
                    this.searchRecursiveCalls();
                    if (!decreasingLoops.isEmpty()) {
                        for (Pair<DecreasingLoop, DecreasingLoop> p: Collection_Util.getPairs(this.decreasingLoops)) {
                            Set<DecreasingLoop> loops = new LinkedHashSet<>();
                            loops.add(p.x);
                            loops.add(p.y);
                            if (DecreasingLoopUtil.areCompatible(loops)) {
                                this.computeExponentialResult(loops);
                                return;
                            }
                        }
                        this.computePolynomialResult(this.decreasingLoops.iterator().next());
                    }
                }
            }

            void searchRecursiveCalls() throws InfiniteLowerBoundException {
                for (Pair<Position, TRSTerm> p : this.rhs.getPositionsWithSubTerms()) {
                    aborter.checkAbortion();
                    Optional<DecreasingLoop> loop = DecreasingLoopUtil.findDecreasingLoop(this.lhs, this.rhs, p.x);
                    if (loop.isPresent()) {
                        if (loop.get().isNonDecreasing()) {
                            throw new InfiniteLowerBoundException(new InfiniteLowerBoundProof(loop.get()));
                        }
                        this.decreasingLoops.add(loop.get());
                    }
                }
            }

            void computePolynomialResult(DecreasingLoop loop) {
                Rule rule = this.rule();
                DecreasingLoopProof proof = new DecreasingLoopProof(loop);
                this.noteProof(rule, proof);
            }

            void noteProof(Rule rule, DecreasingLoopProof proof) {
                if (!proved.containsKey(rule)) {
                    proved.put(rule, proof);
                }
            }

            void computeExponentialResult(Set<DecreasingLoop> loops) throws ExponentialLowerBoundException {
                assert loops.size() > 1;
                DecreasingLoopProof proof = new DecreasingLoopProof(loops);
                throw new ExponentialLowerBoundException(proof);
            }

            Rule rule() {
                return new Rule(this.lhs, this.rhs);
            }

        }
    }


    static class InfiniteLowerBoundProof extends DefaultProof {

        DecreasingLoop loop;

        InfiniteLowerBoundProof(DecreasingLoop loop) {
            this.loop = loop;
        }

        @Override
        public String export(Export_Util o, VerbosityLevel level) {
            String res = o.escape("The following loop proves infinite runtime complexity:") + o.newline();
            res += this.loop.export(o) + o.newline();
            return res;
        }

    }

    static private class DecreasingLoopProof extends DefaultProof {

        Set<DecreasingLoop> loops;

        DecreasingLoopProof(DecreasingLoop loop) {
            this.loops = Collections.singleton(loop);
        }

        public ComplexityValue complexity() {
            if (this.loops.size() == 1) {
                return ComplexityValue.linear();
            } else {
                return ComplexityValue.exponential();
            }
        }

        DecreasingLoopProof(Set<DecreasingLoop> loops) {
            this.loops = loops;
        }

        @Override
        public String export(Export_Util o, VerbosityLevel level) {
            StringBuilder sb = new StringBuilder();
            sb.append(o.escape("The following loop(s) give(s) rise to the lower bound ")
                         + this.complexity().export(o, o.Omega()) + o.escape(":") + o.newline());
            for (DecreasingLoop loop : this.loops) {
                sb.append(loop.export(o) + o.newline());
            }
            return sb.toString();
        }

    }

    @Override
    public Result process(BasicObligation obl, BasicObligationNode oblNode, Abortion aborter, RuntimeInformation rti) {
        return new Worker((DecreasingLoopProblem) obl, aborter).process();
    }

    @Override
    public boolean isApplicable(BasicObligation origObl) {
        if (!(origObl instanceof DecreasingLoopProblem)) {
            return false;
        }
        DecreasingLoopProblem obl = (DecreasingLoopProblem) origObl;
        return (!obl.isInnermost() || obl.STerminates()) && Options.certifier == Certifier.NONE;
    }

}
