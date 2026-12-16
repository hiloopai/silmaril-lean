module

public import Silmaril.SSA.NativeEquations.Defs
import Silmaril.Proofs.SSA.NativeEquations.Exits

/-! # Inherited equality at one exit of Neel Krishnaswami's lexical SSA -/

public section

namespace SSA.NativeEquations

variable {S : Sig} {Γ L : Ctx S} {A : S.Ty}

/-- Fix any exit, even among repeated payload types. Forwarding to it preserves
and reflects the full λ_iter equations, including effects and recursion. -/
theorem send_iff (x : Var L A) {a b : Tm S .imp Γ A} :
    Rgn.Eqv (send x a) (send x b) ↔ Eqv a b :=
  ⟨Proofs.send_reflects x, fun h => Rgn.Eqv.let_congr_tm h _⟩

end SSA.NativeEquations
