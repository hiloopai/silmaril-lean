module

public import Silmaril.SSA.NativeEquations.Continuous.Defs

/-! # The unit-context instance of indexed Elgot laws -/

public section

namespace SSA.NativeEquations.Continuous.Proofs

open Silmaril.Elgot

universe u

variable (M : ContMonad.{u}) {Δ A B : Type u}

theorem lawful : LawfulElgotMonad (Run M) where
  fixpoint f := by
    funext a
    exact M.iter_apply (fun p => f p.2) (PUnit.unit, a)
  naturality f g := by
    funext a
    exact congrFun (M.iter_bind (fun p => f p.2) (fun p => g p.2)) (PUnit.unit, a)
  codiagonal f := by
    funext a
    exact congrFun (M.iter_codiag (fun p => f p.2)) (PUnit.unit, a)
  uniformity f g h comm := by
    funext a
    change M.iter _ _ = M.bind (M.ret (h a)) _
    rw [M.ret_bind]
    apply congrFun (M.iter_unif (fun p => h p.2) (fun p => f p.2) (fun p => g p.2) ?_) (PUnit.unit, a)
    funext p
    have hc := congrFun comm p.2
    change M.bind (f p.2) (fun z => M.ret (Sum.map id h z)) = M.bind (M.ret (h p.2)) g at hc
    rw [M.ret_bind] at hc
    change M.bind (f p.2) _ = g (h p.2)
    rw [← hc]
    congr 1
    funext z
    cases z <;> rfl

theorem repeat_bot (h : Δ × A → A) :
    M.iter (B := B) (fun p => M.ret (.inr (h p))) = ⊥ := by
  apply le_antisymm _ bot_le
  apply Dom.lfp_le (M.iterF_cont _).monotone
  intro p
  simp only [ContMonad.iterF, M.ret_bind, Sum.elim_inr]
  exact le_rfl

end SSA.NativeEquations.Continuous.Proofs
