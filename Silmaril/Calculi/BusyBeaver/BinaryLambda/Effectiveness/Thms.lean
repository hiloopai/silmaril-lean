module

public import Silmaril.Calculi.BusyBeaver.BinaryLambda.Effectiveness.Defs
import Silmaril.Proofs.Calculi.BusyBeaver.BinaryLambda.Effectiveness.Correctness
import Silmaril.Proofs.Calculi.BusyBeaver.BinaryLambda.Effectiveness.TermCode

public section

namespace Silmaril.Calculi.BusyBeaver.BinaryLambda

open Cslib.LambdaCalculus.LocallyNameless

/-- Word halting is exact decoding followed by the strategy's term halting predicate. -/
theorem wordHalts_iff_decoded_halts {word : List Bool} :
    WordHalts word ↔ ∃ term, decode word = some term ∧ Halts term :=
  Proofs.wordHalts_iff_decoded_halts

/-- Full β-normal-form reachability agrees with CSLib's leftmost normalization
on exactly decoded closed words. -/
theorem halts_iff_leftmost {word : List Bool} :
    WordHalts word ↔ ∃ term normal, decode word = some term ∧ Closed term ∧
      Relation.ReflTransGen Untyped.Term.Leftmost (toCSLib term) normal ∧
      normal.BetaNormal :=
  Proofs.halts_iff_leftmost

/-- The Boolean certificate check is primitive recursive in the word and certificate index. -/
theorem primrec_checkCertificate : Primrec₂ checkCertificate :=
  Proofs.primrec_checkCertificate

/-- Every accepted certificate proves closed-word full normalization. -/
theorem checkCertificate_sound {word : List Bool} {index : Nat}
    (h : checkCertificate word index = true) : WordHalts word :=
  Proofs.checkCertificate_sound h

/-- Every halting word has an accepted certificate. -/
theorem checkCertificate_complete {word : List Bool} (h : WordHalts word) :
    ∃ index, checkCertificate word index = true :=
  Proofs.checkCertificate_complete h

end Silmaril.Calculi.BusyBeaver.BinaryLambda
