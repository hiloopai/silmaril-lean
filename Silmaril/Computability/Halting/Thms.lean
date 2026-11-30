module

public import Silmaril.Computability.Halting.Defs
public import Silmaril.Logic.Halting.Catalogue.Thms
import Silmaril.Proofs.Computability.Halting.Adapters

@[expose] public section

namespace Silmaril.Computability.Halting

open Silmaril.Logic.Halting.Catalogue
open Nat.Partrec (Code)

theorem code_halts_iff (code : Code) (input : Nat) :
    (codePoint code input).Halts ↔ (code.eval input).Dom :=
  Silmaril.Proofs.Computability.Halting.code_halts_iff code input

theorem code_haltsWithin_iff (code : Code) (input bound : Nat) :
    (codePoint code input).HaltsWithin bound ↔ ∃ output, code.evaln bound input = some output :=
  Silmaril.Proofs.Computability.Halting.code_haltsWithin_iff code input bound

/-- Encoding and decoding preserve exactly the same evaluator budgets. -/
theorem encoded_sameBounds (code : Code) (input : Nat) :
    (numericPoint code.encodeCode input).SameBounds (codePoint code input) :=
  Silmaril.Proofs.Computability.Halting.encoded_sameBounds code input

/-- The translation preserves halting. The CSLib correctness theorem applies on
the domain of the source code and yields a redex-free target after the observation. -/
theorem codeToSKI_implies (code : Code) (input : Nat) :
    (codePoint code input).Implies (skiPoint (codeToSKI code input)) :=
  Silmaril.Proofs.Computability.Halting.codeToSKI_implies code input

theorem urm_halts_iff (program : Cslib.URM.Program) (input : List Nat) :
    (urmPoint program input).Halts ↔ Cslib.URM.Halts program input :=
  Silmaril.Proofs.Computability.Halting.urm_halts_iff program input

end Silmaril.Computability.Halting
