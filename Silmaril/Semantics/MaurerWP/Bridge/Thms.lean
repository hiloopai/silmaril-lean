module

public import Silmaril.Semantics.MaurerWP.Bridge.Defs
public import Silmaril.Semantics.MaurerWP.Footprint.Thms

/-! Final-state specifications on both total Maurer interfaces and on partial
operation models. No injectivity or surjectivity of the interpretation is needed. -/

public section

namespace Silmaril.Semantics.MaurerWP

open MaurerMachine
universe u j
variable (C : Computer.{u}) (H : Machine.{u}) {ι : Type j}

@[simp] theorem run_computer (w : List C.Op) (s : C.State) :
    run (total C.step) w s = some (C.run w s) := run_total C.step w s

@[simp] theorem run_machine (w : List H.A) (s : H.State) :
    run (total H.step) w s = some (H.run w s) := run_total H.step w s

theorem wp_computer (w : List C.Op) (Q : C.State → Prop) (s : C.State) :
    wp (total C.step) w Q s ↔ Q (C.run w s) := wp_of_run (run_computer C w s)

theorem wp_machine (w : List H.A) (Q : H.State → Prop) (s : H.State) :
    wp (total H.step) w Q s ↔ Q (H.run w s) := wp_of_run (run_machine H w s)

/-- Check feasibility on the four-tuple and inclusion of the required transitions. -/
theorem computer_satisfies_iff {n : Model C.Op C.State} (h : Submodel n (total C.step))
    (d : ι → Request C.Op C.State) :
    Satisfies n d ↔ (∀ i, (d i).post (C.run (d i).word (d i).start)) ∧
      Submodel (least (total C.step) d) n := by
  rw [satisfies_iff h]
  simp only [Satisfies, wp_computer]

/-- Here the alphabet consists of action names, which may be masked independently. -/
theorem machine_satisfies_iff {n : Model H.A H.State} (h : Submodel n (total H.step))
    (d : ι → Request H.A H.State) :
    Satisfies n d ↔ (∀ i, (d i).post (H.run (d i).word (d i).start)) ∧
      Submodel (least (total H.step) d) n := by
  rw [satisfies_iff h]
  simp only [Satisfies, wp_machine]

@[simp] theorem liftOps_total : liftOps H (total H.computer.step) = total H.step := rfl

theorem liftOps_mono {m n : Model H.computer.Op H.State} (h : Submodel m n) :
    Submodel (liftOps H m) (liftOps H n) := fun a => h (H.op a)

theorem run_liftOps (m : Model H.computer.Op H.State) (w : List H.A) (s : H.State) :
    run (liftOps H m) w s = run m (w.map H.op) s := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih => simp only [List.map_cons, run_cons, liftOps, funext ih]

theorem wp_liftOps (m : Model H.computer.Op H.State)
    (w : List H.A) (Q : H.State → Prop) (s : H.State) :
    wp (liftOps H m) w Q s ↔ wp m (w.map H.op) Q s := by simp only [wp, run_liftOps]

theorem satisfies_liftOps (m : Model H.computer.Op H.State) (d : ι → Request H.A H.State) :
    Satisfies (liftOps H m) d ↔ Satisfies m (opRequests H d) := by
  simp only [Satisfies, opRequests, wp_liftOps]

/-- For restrictions shared by aliases, minimize the operation model on
translated requests. The reference itself can already be partial. -/
theorem op_satisfies_iff {m n : Model H.computer.Op H.State} (h : Submodel n m)
    (d : ι → Request H.A H.State) :
    Satisfies (liftOps H n) d ↔
      Satisfies (liftOps H m) d ∧ Submodel (least m (opRequests H d)) n := by
  rw [satisfies_liftOps, satisfies_liftOps, satisfies_iff h]

theorem least_liftOps (m : Model H.computer.Op H.State) (d : ι → Request H.A H.State)
    (sat : Satisfies (liftOps H m) d) :
    Submodel (least (liftOps H m) d) (liftOps H (least m (opRequests H d))) :=
  least_below (liftOps_mono H (least_submodel m _))
    ((satisfies_liftOps ..).mpr (least_satisfies ((satisfies_liftOps ..).mp sat)))

end Silmaril.Semantics.MaurerWP
