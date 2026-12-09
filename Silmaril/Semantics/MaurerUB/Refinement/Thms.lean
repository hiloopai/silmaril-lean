module

public import Silmaril.Semantics.MaurerUB.Refinement.Defs
public import Silmaril.Semantics.MaurerUB.Category.Thms
public import Silmaril.Semantics.MaurerWP.Bridge.Thms
import Silmaril.Proofs.Semantics.MaurerUB.Refinement

/-! The order is inclusion of defined transitions. Refinement can resolve UB.
For a named machine, leastness is measured on operation–input pairs. -/

public section

namespace Silmaril.Semantics.MaurerUB

open CategoryTheory
universe u v

namespace Computer

variable (C : Computer.{u}) {ι : Type v}

@[simp] theorem withStep_self : C.withStep C.step = C := rfl

theorem least_sufficient {d : ι → MaurerWP.Request C.Op C.State}
    (sat : MaurerWP.Satisfies C.step d) :
    MaurerWP.Submodel (C.least d).step C.step ∧ MaurerWP.Satisfies (C.least d).step d ∧
      ∀ n, MaurerWP.Submodel n C.step → MaurerWP.Satisfies n d →
        MaurerWP.Submodel (C.least d).step n :=
  MaurerWP.least_sufficient sat

end Computer

namespace Machine

variable (H : Machine.{u}) {m n : MaurerWP.Model H.computer.Op H.State}

@[simp] theorem withStep_self : H.withStep H.computer.step = H := rfl

theorem coherent : H.Coherent H.step := fun _ _ e => congrArg H.computer.step e

theorem liftTable_step {f : MaurerWP.Model H.A H.State} (h : H.Coherent f) :
    (H.withStep (H.liftTable f)).step = f :=
  Proofs.Semantics.MaurerUB.lift_table H h

theorem realizable_iff (f : MaurerWP.Model H.A H.State) :
    (∃ m, (H.withStep m).step = f) ↔ H.Coherent f :=
  ⟨fun ⟨m, e⟩ => e ▸ (H.withStep m).coherent, fun h => ⟨H.liftTable f, H.liftTable_step h⟩⟩

theorem step_refine (h : MaurerWP.Submodel m n) :
    MaurerWP.Submodel (H.withStep m).step (H.withStep n).step :=
  fun a => h (H.op a)

theorem replies_refine (h : MaurerWP.Submodel m n) {w : List H.A} {s t : H.State}
    (r : (H.withStep m).run w s = some t) :
    (H.withStep n).run w s = some t ∧
      (H.withStep n).replies w s = (H.withStep m).replies w s :=
  ⟨(H.step_refine h).run r, Proofs.Semantics.MaurerUB.replies_refine H h r⟩

theorem inclusion_interpret (h : MaurerWP.Submodel m n) :
    Word.inclusion (H.step_refine (m := m) (n := n) h) ⋙ (H.withStep n).interpret =
      (H.withStep m).interpret ⋙ Word.inclusion (m := m) (n := n) h := rfl

theorem restrict_computer (keep : H.computer.Op → H.State → Prop) :
    (H.restrict keep).computer = H.computer.restrict keep := rfl

theorem restrict_step (keep : H.computer.Op → H.State → Prop) :
    (H.restrict keep).step = MaurerWP.restrict H.step (fun a s => keep (H.op a) s) := rfl

theorem mask_step (enabled : H.computer.Op → Prop) :
    (H.mask enabled).step = MaurerWP.mask H.step (enabled ∘ H.op) := rfl

theorem run_mask (enabled : H.computer.Op → Prop) (w : List H.A) (s t : H.State) :
    (H.mask enabled).run w s = some t ↔ H.run w s = some t ∧ ∀ a ∈ w, enabled (H.op a) :=
  MaurerWP.run_mask H.step (enabled ∘ H.op) w s t

variable {ι : Type v} (d : ι → MaurerWP.Request H.A H.State)

theorem satisfies_iff_ops :
    MaurerWP.Satisfies H.step d ↔ MaurerWP.Satisfies H.computer.step (H.requests d) := by
  unfold MaurerWP.Satisfies MaurerWP.wp requests
  exact forall_congr' fun i => exists_congr fun t =>
    and_congr_left' (iff_of_eq (congrArg (· = some t) (H.run_eq _ _)))

theorem footprint_ops (o : H.computer.Op) (x : H.State) :
    MaurerWP.footprint H.computer.step (H.requests d) o x ↔
      ∃ a, H.op a = o ∧ MaurerWP.footprint H.step d a x := by
  simp only [MaurerWP.footprint, requests, Proofs.Semantics.MaurerUB.visits_op]
  exact ⟨fun ⟨i, a, e, v⟩ => ⟨a, e, i, v⟩, fun ⟨a, e, i, v⟩ => ⟨i, a, e, v⟩⟩

theorem least_computer : (H.least d).computer = H.computer.least (H.requests d) := rfl

theorem least_submodel : MaurerWP.Submodel (H.least d).computer.step H.computer.step :=
  MaurerWP.least_submodel _ _

/-- The least set of pairs is closed under all aliases, including unused names. -/
theorem least_defined (sat : MaurerWP.Satisfies H.step d) (a : H.A) (x : H.State) :
    (∃ y, (H.least d).step a x = some y) ↔
      ∃ b, H.op b = H.op a ∧ MaurerWP.footprint H.step d b x :=
  (MaurerWP.least_defined ((H.satisfies_iff_ops d).mp sat) (H.op a) x).trans
    (H.footprint_ops d _ _)

theorem least_satisfies (sat : MaurerWP.Satisfies H.step d) :
    MaurerWP.Satisfies (H.least d).step d :=
  ((H.least d).satisfies_iff_ops d).mpr (MaurerWP.least_satisfies ((H.satisfies_iff_ops d).mp sat))

/-- Complete interval of sufficient operation tables below the reference. -/
theorem satisfies_iff (h : MaurerWP.Submodel m H.computer.step) :
    MaurerWP.Satisfies (H.withStep m).step d ↔
      MaurerWP.Satisfies H.step d ∧ MaurerWP.Submodel (H.least d).computer.step m :=
  ((H.withStep m).satisfies_iff_ops d).trans
    ((MaurerWP.satisfies_iff (d := H.requests d) h).trans (and_congr_left' (H.satisfies_iff_ops d).symm))

theorem mask_satisfies (enabled : H.computer.Op → Prop) :
    MaurerWP.Satisfies (H.mask enabled).step d ↔
      MaurerWP.Satisfies H.step d ∧ ∀ o, MaurerWP.used (H.requests d) o → enabled o :=
  ((H.mask enabled).satisfies_iff_ops d).trans
    ((MaurerWP.mask_satisfies _ enabled (H.requests d)).trans (and_congr_left' (H.satisfies_iff_ops d).symm))

/-- On embedded machines these constructions specialize to the WP bridge. -/
theorem total_withStep (T : MaurerMachine.Machine.{u})
    (k : MaurerWP.Model T.computer.Op T.State) :
    ((total T).withStep k).step = MaurerWP.liftOps T k := rfl

theorem total_requests (T : MaurerMachine.Machine.{u}) (r : ι → MaurerWP.Request T.A T.State) :
    (total T).requests r = MaurerWP.opRequests T r := rfl

end Machine
end Silmaril.Semantics.MaurerUB
