module

public import Silmaril.Automata.Cellular.Elementary.Thms
public import Mathlib.Computability.TuringMachine.ToPartrec
import Silmaril.Proofs.Automata.Cellular.Elementary.Turing

public section

namespace Silmaril.Automata.Cellular.Elementary

/-- Finite-window evaluation for Rule 110 is primitive recursive in the time and input row. -/
theorem primrec_evolveWindow_rule110 : Primrec₂ (evolveWindow (localRule rule110)) :=
  Proofs.primrec_evolveWindow_rule110

open Encodable Turing.PartrecToTM2

/-- One Mathlib TM2 program evaluates Rule 110 on every finite window. Its input stack
contains the encoding of the time and initial row as one natural number. At halt the
stack contains the encoding of the resulting row. The program has finite control support. -/
theorem tm2_evolveWindow_rule110 :
    ∃ code : Turing.ToPartrec.Code,
      (∀ (time : Nat) (cells : List Bool),
        StateTransition.eval (Turing.TM2.step tr) (init code [encode (time, cells)]) =
          Part.some (halt [encode (evolveWindow (localRule rule110) time cells)])) ∧
      @Turing.TM2.Supports _ _ _ _ ⟨trNormal code Cont'.halt⟩ tr (codeSupp code Cont'.halt) :=
  Proofs.tm2_evolveWindow_rule110

end Silmaril.Automata.Cellular.Elementary
