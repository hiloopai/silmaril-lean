module

public import Silmaril.Proofs.SSA.SchedulerRecords.Cancel
import Silmaril.SSA.RecordSaturation.Heap.Thms
import Silmaril.SSA.ReturningRecords.Scheduler.Thms
import Silmaril.SSA.RuleCorrespondence.Labels

/-! Independent proofs for Neel Krishnaswami's base equations in *ssa-v2*.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/comparisons/scheduler-records.md`. -/

public section
namespace SSA.SchedulerRecords.Proofs
open Ref SSA.Std ReturningRecords.Scheduler
open Silmaril.SSA.AssertionCompleteness (realize)
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy}
local notation "I" => model N
open BasePreservation.Escape
open RecordSaturation ReturningRecords
open Silmaril.SSA.AssertionCompleteness (fragment)
variable {L : LTyR (model N) Γ l} {M U : LTyR (model N) Γ k} {Y : sig.Ty} {B : LTyR (model N) (Y :: Γ) k}
  {p q : Bool → Lbl sig Γ l k} {s t : Lbl sig Γ l k}

theorem fixed {a : sig.CTy} {u : LTm sig Γ l a} (h : HeapProgram u) (b : Bool) :
    resolve b (realize I u) = realize I u := by
  induction u with
  | op f v r ih =>
    cases f <;> dsimp [HeapProgram, fragment, realize, resolve, resolveCall] at * <;> simp_all
  | stoup | top | abort => rfl
  | _ =>
    dsimp only [HeapProgram, fragment, realize, resolve] at *
    simp_all

private theorem heap {a : sig.CTy} {u : LTm sig Γ l a} (h : Straight u) : HeapProgram u := by
  induction u <;> dsimp [HeapProgram, Straight, fragment] at * <;> simp_all

theorem straight (a : ∀ b, Straight (p b)) (d : ∀ b, Straight (q b)) : HeapBranches M p q :=
  ⟨fun b => heap (a b), fun b => heap (d b), fun b => .inl ⟨a b, d b⟩⟩

theorem necessary {v w : RTm I Γ l (.lab k)} (d : Proven (.eqLab L v w M)) : Replies M v w :=
  fun b γ x h hh => (sound (preserve b d)).2.2 γ x h hh _ h (SepAlg.join_emp h)

/-- Resolve only after rewriting the endpoint in the *target* context. -/
private theorem specializes (e : LEqv s (scheduled p))
    (a : Proven (.lab .part L (realize I s) (M.set .none))) (b : Bool) (ok : HeapProgram (p b)) :
    Proven (.eqLab L (resolve b (realize I s)) (realize I (p b)) M) := by
  have path : Proven (.eqLab L (realize I s) (choose (fun j => realize I (p j))) M) := lift e a
  have typ := (BasePreservation.Endpoints.label (fun _ _ _ _ h => h) path).2
  have step := (peel typ b).effEqLab (M' := M) rfl (LTyR.set_set ..)
  rw [fixed ok b] at step
  exact (preserve b path).transLab step

theorem complete (e : LEqv s (scheduled p)) (f : LEqv t (scheduled q)) (ok : HeapBranches M p q)
    (a : Proven (.lab .part L (realize I s) (M.set .none)))
    (d : Proven (.lab .part L (realize I t) (M.set .none)))
    (same : Replies M (realize I s) (realize I t)) :
    Proven (.eqLab L (realize I s) (realize I t) M) := by
  have atReply (b : Bool) : Proven (.eqLab L (realize I (p b)) (realize I (q b)) M) := by
    have x := specializes e a b (ok.first b)
    have y := specializes f d b (ok.second b)
    have dx := (BasePreservation.Endpoints.label (fun _ _ _ _ h => h) x).2
    have dy := (BasePreservation.Endpoints.label (fun _ _ _ _ h => h) y).2
    have agree γ z w (hw : w ∈ M.at γ z) :
        (model N).M.out ((realize I (p b)).den γ z) w = (model N).M.out ((realize I (q b)).den γ z) w :=
      ((sound x).2.2 γ z w hw _ w (SepAlg.join_emp w)).symm.trans
        ((same b γ z w hw).trans ((sound y).2.2 γ z w hw _ w (SepAlg.join_emp w)))
    rcases ok.runs b with ⟨hx, hy⟩ | hx | hy
    · exact (bare_iff hx hy dx dy).mpr agree
    · exact (label_iff (ok.first b) (ok.second b) hx dx dy).mpr agree
    · exact ((label_iff (ok.second b) (ok.first b) hy dy dx).mpr (fun γ z w hw => (agree γ z w hw).symm)).symmLab
  have both : Proven (.eqLab L (realize I (scheduled p)) (realize I (scheduled q)) M) :=
    assemble (p := fun b => realize I (p b)) (q := fun b => realize I (q b)) atReply
  exact (lift e a).transLab (both.transLab (lift f d).symmLab)

theorem meet (e : LEqv s (scheduled p)) (f : LEqv t (scheduled q)) (ok : HeapBranches (M.meet U) p q)
    (d : Proven (.eqLab L (realize I s) (realize I t) M))
    (h : Proven (.eqLab L (realize I s) (realize I t) U)) :
    Proven (.eqLab L (realize I s) (realize I t) (M.meet U)) := by
  obtain ⟨a, c⟩ := BasePreservation.Endpoints.label (fun _ _ _ _ h => h) d
  obtain ⟨u, v⟩ := BasePreservation.Endpoints.label (fun _ _ _ _ h => h) h
  apply complete e f ok (BaseRecordEquality.set_none_meet M U ▸ a.meet u)
    (BaseRecordEquality.set_none_meet M U ▸ c.meet v)
  intro b γ x w hw
  have eq := RuleCorrespondence.label_meet_iff.mpr ⟨sound (preserve b d), sound (preserve b h)⟩
  exact eq.2.2 γ x w hw _ w (SepAlg.join_emp w)

theorem hide_grades (B : LTyR I (Y :: Γ) k) : (B.set .none).ex = B.ex.set .none := by
  induction B <;> dsimp only [LTyR.ex, LTyR.set]
  simp only [*]

theorem ex (e : LEqv s (scheduled p)) (f : LEqv t (scheduled q)) (ok : HeapBranches B.ex p q)
    (d : Proven (.eqLab L.wk (realize I s).wk (realize I t).wk B)) :
    Proven (.eqLab L (realize I s) (realize I t) B.ex) := by
  obtain ⟨a, c⟩ := BasePreservation.Endpoints.label (fun _ _ _ _ h => h) d
  apply complete e f ok (hide_grades B ▸ a.exLab) (hide_grades B ▸ c.exLab)
  intro b γ x w hw
  have eq : EqLab L (resolve b (realize I s)) (resolve b (realize I t)) B.ex := by
    apply RuleCorrespondence.label_ex_iff.mpr
    dsimp only [RTm.wk]
    rw [← resolve_ren, ← resolve_ren]
    exact sound (preserve b d)
  exact eq.2.2 γ x w hw _ w (SepAlg.join_emp w)

end SSA.SchedulerRecords.Proofs
