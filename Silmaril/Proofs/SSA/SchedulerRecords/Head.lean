module

public import Silmaril.SSA.SchedulerRecords.Defs
public import Silmaril.SSA.Krishnaswami.Lab.Derived.Thms

/-! Independent proofs for Neel Krishnaswami's base equations in *ssa-v2*.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/comparisons/scheduler-records.md`. -/

public section
namespace SSA.SchedulerRecords.Proofs
open SSA.Std ReturningRecords.Scheduler
open Silmaril.SSA.AssertionCompleteness (fragment)
variable {Γ : Ctx sig} {l : sig.LTy} {A : sig.Ty}

private theorem split_bit (r : Reg sig (Bit :: Γ) l) :
    LEqv (.case (.var .z) (r.subst₁ (bit false)).wk.wk (r.subst₁ (bit true)).wk.wk) r := by
  have eta := LEqv.case_eta (.var .z) (r.wk₁ (B := Bit))
  rw [LTm.wk₁_subst₁_var] at eta
  refine (LEqv.case_congr (.refl _) ?_ ?_).trans eta
  · rw [LTm.substTop_eq]
    dsimp only [LTm.wk]
    rw [LTm.ren_subst₁, LTm.ren_subst₁]
    exact LEqv.subst₁_congr _ (.inl_congr (VEqv.unit_eta _).symm)
  · rw [LTm.substTop_eq]
    dsimp only [LTm.wk]
    rw [LTm.ren_subst₁, LTm.ren_subst₁]
    exact LEqv.subst₁_congr _ (.inr_congr (VEqv.unit_eta _).symm)

private theorem call {t : Lbl sig Γ l (.arr A)} {r : Reg sig (A :: Γ) l}
    (h : LEqv t (.lam r)) :
    LEqv (LTm.app t.wk.wk.wk (.var (.s (.s .z))) : Reg sig (.unit :: Bit :: A :: Γ) l) r.wk.wk := by
  have a : LEqv (.app t.wk (.var .z)) r := by
    have b := LEqv.arr_beta (r.wk₁ (B := A)) (.var .z)
    rw [LTm.wk₁_subst₁_var] at b
    exact (LEqv.app_congr h.wk (.refl _)).trans b
  have eq := (a.wk (B := Bit)).wk (B := .unit)
  dsimp [LTm.wk, LTm.ren, Tm.ren, Ren.wk] at eq ⊢
  exact eq

theorem head (v : Tm sig .pure (A :: Γ) .unit) (r : Reg sig (Bit :: A :: Γ) l) :
    LEqv (.lam (.op (S := sig) .ch v r)) (scheduled (branch r)) := by
  let x := branch r false
  let y := branch r true
  have d := LEqv.slet_beta (.pair x y) (route none (.arr A))
  refine (d.trans (LEqv.lam_congr (LEqv.op_congr (S := sig) .ch (VEqv.unit_eta v).symm ?_))).symm
  refine (LEqv.case_congr (.refl _) ?_ ?_).trans (split_bit r)
  · exact call (LEqv.fst_pair x y)
  · exact call (LEqv.snd_pair x y)

private theorem fragment_subst {Δ : Ctx sig} {c : sig.CTy} (r : LTm sig Γ l c)
    (σ : Subst Γ Δ) (loops : Prop) (ops : sig.EOp → Prop) :
    fragment loops ops (r.subst σ) ↔ fragment loops ops r := by
  induction r generalizing Δ <;> dsimp only [fragment, LTm.subst] <;> simp only [*]

theorem branch_straight {r : Reg sig (Bit :: A :: Γ) l} (h : RecordSaturation.Straight r) (b : Bool) :
    RecordSaturation.Straight (branch r b) :=
  (fragment_subst r _ _ _).mpr h

theorem branch_heap {r : Reg sig (Bit :: A :: Γ) l} (h : ReturningRecords.HeapProgram r) (b : Bool) :
    ReturningRecords.HeapProgram (branch r b) :=
  (fragment_subst r _ _ _).mpr h

end SSA.SchedulerRecords.Proofs
