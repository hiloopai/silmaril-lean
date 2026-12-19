module

public import Silmaril.SSA.SchedulerRecords.Defs
public import Silmaril.SSA.BasePreservation.Endpoints.Thms
public import Silmaril.SSA.Conservativity.Sequential
import Silmaril.SSA.RestrictiveExits.Sequential.Thms

/-! Independent proofs for Neel Krishnaswami's base equations in *ssa-v2*.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/comparisons/scheduler-records.md`. -/

public section
namespace SSA.SchedulerRecords.Proofs
open Ref SSA.Std ReturningRecords.Scheduler
open Silmaril.SSA.AssertionCompleteness (realize)
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy}
local notation "I" => model N
open BasePreservation.Escape

theorem embedding {p : sig.CTy} (v : LTm sig Γ l p) : realize I v = Conservativity.Sequential.embed I v := by
  induction v <;> dsimp only [realize, Conservativity.Sequential.embed] <;> simp only [*]

theorem lift {L : LTyR I Γ l} {M : LTyR I Γ k} {s t : Lbl sig Γ l k}
    (e : LEqv s t) (d : Proven (.lab .part L (realize I s) (M.set .none))) :
    Proven (.eqLab L (realize I s) (realize I t) M) := by
  rw [embedding] at d
  rw [embedding, embedding]
  exact (Silmaril.SSA.RestrictiveExits.Sequential.lift_heap e d).effEqLab rfl (LTyR.set_set ..)

theorem resolved (b : Bool) (k : sig.LTy) :
    resolve b (realize I (route (Γ := Γ) none k)) = realize I (route (some b) k) := by
  induction k <;> dsimp only [route, resolve, resolveCall, realize, jump]
  simp only [*]

theorem route_wk (k : sig.LTy) (Y : sig.Ty) :
    (realize I (route (Γ := Γ) none k)).wk (A := Y) = realize I (route none k) := by
  induction k <;> dsimp only [RTm.wk, RTm.ren, route, jump, realize, Tm.ren, Ren.lift] at * <;> simp_all

/-- Resolving a routing program selects one entire copy of the record. -/
theorem contracts (k : sig.LTy) :
    LEqv (route (Γ := Γ) (some false) k) (.fst .stoup) ∧
    LEqv (route (Γ := Γ) (some true) k) (.snd .stoup) := by
  induction k with
  | top => exact ⟨(LEqv.top_eta _).symm, (LEqv.top_eta _).symm⟩
  | arr A =>
    let X : Reg sig (.unit :: A :: Γ) (.prod (.arr A) (.arr A)) := .app (.fst .stoup) (.var (.s .z))
    let Y : Reg sig (.unit :: A :: Γ) (.prod (.arr A) (.arr A)) := .app (.snd .stoup) (.var (.s .z))
    constructor
    · refine (LEqv.lam_congr ((LEqv.let_beta _ _).trans ?_)).trans (LEqv.arr_eta _)
      have eq := LEqv.case_beta_l .unit X Y
      dsimp [jump, bit, LTm.subst₁, LTm.subst, Tm.subst, Subst.lift, Subst.cons,
        Subst.id, LTm.wk, LTm.ren, Tm.wk, Tm.ren, Ren.wk, X, Y] at eq ⊢
      simp [Tm.ren] at eq ⊢
      exact eq
    · refine (LEqv.lam_congr ((LEqv.let_beta _ _).trans ?_)).trans (LEqv.arr_eta _)
      have eq := LEqv.case_beta_r .unit X Y
      dsimp [jump, bit, LTm.subst₁, LTm.subst, Tm.subst, Subst.lift, Subst.cons,
        Subst.id, LTm.wk, LTm.ren, Tm.wk, Tm.ren, Ren.wk, X, Y] at eq ⊢
      simp [Tm.ren] at eq ⊢
      exact eq
  | prod a b h j =>
    constructor
    · refine (LEqv.pair_congr ?_ ?_).trans (LEqv.pair_eta _)
      · exact ((LEqv.slet_congr (.refl _) h.1).trans (.slet_beta ..)).trans (.fst_pair ..)
      · exact ((LEqv.slet_congr (.refl _) j.1).trans (.slet_beta ..)).trans (.fst_pair ..)
    · refine (LEqv.pair_congr ?_ ?_).trans (LEqv.pair_eta _)
      · exact ((LEqv.slet_congr (.refl _) h.2).trans (.slet_beta ..)).trans (.snd_pair ..)
      · exact ((LEqv.slet_congr (.refl _) j.2).trans (.slet_beta ..)).trans (.snd_pair ..)

end SSA.SchedulerRecords.Proofs
