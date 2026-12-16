module

public import Silmaril.SSA.NativeEquations.Continuous.Defs
import Silmaril.Proofs.SSA.NativeEquations.Continuous

/-! # Native Elgot laws for Neel Krishnaswami's ω-continuous models -/

public section

namespace SSA.NativeEquations.Continuous

universe u

variable (M : ContMonad.{u}) {Δ A B : Type u}

instance : Silmaril.Elgot.LawfulElgotMonad (Run M) := Proofs.lawful M

/-- Freezing a parameter commutes with native iteration. -/
theorem iter_at (b : Δ × A → Run M (B ⊕ A)) (d : Δ) (a : A) :
    Silmaril.Elgot.iter (fun x => b (d, x)) a = M.iter b (d, a) :=
  (congrFun (M.iter_reidx (fun _ : PUnit => d) b) (PUnit.unit, a)).symm

/-- A loop that purely chooses a next state at every step yields bottom. -/
theorem repeat_bot (h : Δ × A → A) :
    M.iter (B := B) (fun p => M.ret (.inr (h p))) = ⊥ :=
  Proofs.repeat_bot M h

end SSA.NativeEquations.Continuous
