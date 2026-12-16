module

public import Silmaril.SSA.NativeEquations.Loops.Defs
import Silmaril.Proofs.SSA.NativeEquations.Loops

/-! # Reflection between one-block lexical SSA and λ_iter loops -/

public section

namespace SSA.NativeEquations

variable {S : Sig} {Γ L : Ctx S} {A A' B : S.Ty}

/-- The lexical loop implements the iterator at the selected exit, including
effectful initializers, ambient captures and effects on each trip. -/
theorem loopCFG_eqv (x : Var L B) (a : Tm S .imp Γ A) (b : Tm S .imp (A :: Γ) (.sum B A)) :
    Rgn.Eqv (loopCFG x a b) (send x (.iter a b)) :=
  Proofs.loopCFG_eqv x a b

/-- Compare two loops, possibly with different state types. -/
theorem loopCFG_iff (x : Var L B) {a : Tm S .imp Γ A} {b : Tm S .imp (A :: Γ) (.sum B A)}
    {a' : Tm S .imp Γ A'} {b' : Tm S .imp (A' :: Γ) (.sum B A')} :
    Rgn.Eqv (loopCFG x a b) (loopCFG x a' b') ↔ Eqv (.iter a b) (.iter a' b') :=
  ⟨fun h => (send_iff x).mp ((loopCFG_eqv x a b).symm.trans (h.trans (loopCFG_eqv x a' b'))),
   fun h => (loopCFG_eqv x a b).trans (((send_iff x).mpr h).trans (loopCFG_eqv x a' b').symm)⟩

end SSA.NativeEquations
