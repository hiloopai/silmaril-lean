module

public import Silmaril.SSA.SSASharing.Verbatim.Defs
import Silmaril.Proofs.SSA.SSASharing.Verbatim.Round

/-!
# Which atomic bindings survive (B3)?

Neel Krishnaswami proves inherited equality in `Rgn.back_tr` for every
region. The stronger claim about atomic expressions after (B3) in
`notes/ssa.md` §2.8 needs two exceptions even at the least effect.
-/

public section

namespace SSA.Sharing.Verbatim

variable {S : Sig} {Γ L : Ctx S} {A : S.Ty}

/-- Literal recovery includes effectful calls, nested cases and pair destructuring. -/
theorem round_eq {r : Rgn S Γ L} (hr : Kept r) : round r = r :=
  Proofs.round_eq hr

/-- Unit is an atom. CPS substitutes it even when its binder is used. -/
theorem round_unit (S : Sig) : round (bindUnit S) = .br .z .unit :=
  Proofs.round_unit S

theorem round_unit_ne (S : Sig) : round (bindUnit S) ≠ bindUnit S := by
  rw [round_unit]
  intro h
  cases h

/-- Aborting a variable is atomic. CPS drops the continuation and B
reconstructs the one-block lexical encoding of abort. -/
theorem round_abort {ε : Eff} (x : Var Γ .zero) (r : Rgn S (A :: Γ) L) :
    round (.let_ (ε := ε) (.abort (.var x)) r) = Rgn.abort (.var x) :=
  Proofs.round_abort x r

theorem round_abort_ne {ε : Eff} (x : Var Γ .zero) (r : Rgn S (A :: Γ) L) :
    round (.let_ (ε := ε) (.abort (.var x)) r) ≠ .let_ (ε := ε) (.abort (.var x)) r := by
  rw [round_abort]
  intro h
  cases h

end SSA.Sharing.Verbatim
