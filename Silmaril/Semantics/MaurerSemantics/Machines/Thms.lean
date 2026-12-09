module

public import Silmaril.Semantics.MaurerSemantics.Machines.Defs
public import Silmaril.Semantics.MaurerSemantics.Thms
public import Silmaril.Semantics.MaurerWP.Bridge.Thms
public import Silmaril.Semantics.MaurerUB.Thms
public import Silmaril.Semantics.Operational.Projection.Thms
import Silmaril.Proofs.Semantics.MaurerSemantics.Machines

/-! The action interpretation preserves and reflects computations, even if
several actions share an operation. Replies are observed per action. -/

public section

namespace Silmaril.Semantics.MaurerSemantics

open MaurerWP Operational Silmaril.Relational.UB

/-! ## Changing the presentation -/

/-- Strict maps give soundness and readback for the whole execution, including
intermediate configurations. The remaining word fixes the next source label. -/
theorem projection {α β σ τ : Type*} (m : Model α σ) (n : Model β τ)
    (f : σ → τ) (g : α → β) (h : ∀ a s, (m a s).map f = n (g a) (f s)) :
    Projection (lts m) (lts n) (mapConfig f g) g := Proofs.projection m n f g h

/-- Unconditional behavior inclusion plus UB reduction forces equality for
these deterministic programs. Safe refinement instead allows defining UB. -/
theorem refines_iff {α β σ : Type*} (m : Model α σ) (n : Model β σ)
    (w : List α) (v : List β) (s t : σ) :
    (program m).Refines (w, s) (program n) (v, t) ↔ run m w s = run n v t :=
  Proofs.refines_iff m n w v s t

variable (H : MaurerUB.Machine)

theorem op_projection :
    Projection (lts H.step) (lts H.computer.step) (mapConfig id H.op) H.op :=
  projection H.step H.computer.step id H.op (fun _ _ => congrFun Option.map_id _)

theorem op_equivalent (w : List H.A) (s : H.State) :
    (program H.step).Equivalent (w, s) (program H.computer.step) (w.map H.op, s) :=
  ⟨(refines_iff ..).mpr (H.run_eq w s), (refines_iff ..).mpr (H.run_eq w s).symm⟩

theorem op_derives (w : List H.A) (s : H.State) (r : Option H.State) :
    SOS.Derives (rules H.step) ((w, s), r) ↔
      SOS.Derives (rules H.computer.step) ((w.map H.op, s), r) := by
  rw [derives_iff, derives_iff]
  exact iff_of_eq (congrArg (· = r) (H.run_eq w s))

theorem op_denote (w : List H.A) (s : H.State) :
    denote H.step w s = denote H.computer.step (w.map H.op) s := by
  rw [denote_eq, denote_eq]
  exact congrArg result (H.run_eq w s)

/-! ## Recording replies -/

@[simp] theorem withRepliesDecide_eq [DecidableEq H.computer.B] :
    withRepliesDecide H = withReplies H := Proofs.withRepliesDecide_eq H

theorem replies_projection :
    Projection (lts (withReplies H)) (lts H.step) (mapConfig Prod.fst id) id := by
  apply projection
  intro a x
  simp [withReplies, Option.map_map, Function.comp_def]

/-- The initial log is arbitrary, so the same theorem applies to a suffix
executed in the final state of a successful prefix. -/
theorem run_withReplies (w : List H.A) (s : H.State) (log : List Bool) :
    run (withReplies H) w (s, log) =
      (H.run w s).bind (fun t => (H.replies w s).map (fun bs => (t, log ++ bs))) :=
  Proofs.run_withReplies H w s log

theorem replies_return (w : List H.A) (s t : H.State) (bs : List Bool) :
    (program (withReplies H)).May (w, (s, [])) (.returned (t, bs)) ↔
      H.run w s = some t ∧ H.replies w s = some bs := by
  simp [run_withReplies, Option.bind_eq_some_iff, Option.map_eq_some_iff]

theorem replies_ub (w : List H.A) (s : H.State) (log : List Bool) :
    (program (withReplies H)).UBReachable (w, (s, log)) ↔ H.run w s = none := by
  cases h : H.run w s <;> simp [run_withReplies, h]

theorem replies_derives (w : List H.A) (s t : H.State) (bs : List Bool) :
    SOS.Derives (rules (withReplies H)) ((w, (s, [])), some (t, bs)) ↔
      H.run w s = some t ∧ H.replies w s = some bs := by
  rw [derives_return, replies_return]

theorem replies_denote (w : List H.A) (s t : H.State) (bs : List Bool) :
    denote (withReplies H) w (s, []) = Catastrophic.pure (t, bs) ↔
      H.run w s = some t ∧ H.replies w s = some bs := by
  rw [denote_return, replies_return]

/-- A negative reply is an ordinary, safe return. -/
theorem false_return {a : H.A} {s : H.State} (h : H.reply a s = some false) :
    (∃ t, (program (withReplies H)).May ([a], (s, [])) (.returned (t, [false]))) ∧
      ¬ (program (withReplies H)).UBReachable ([a], (s, [])) := by
  obtain ⟨t, step, cell⟩ := (H.reply_eq_iff a s false).mp h
  simp [withReplies, step, (H.read_eq_iff a t false).mpr cell]

/-- With the interpretation and reply cells fixed, recording replies preserves
and reflects refinement on the named actions. Unnamed operations need no comparison. -/
theorem replies_safeRefines_iff (m n : Model H.computer.Op H.State) :
    (smallStep (withReplies (H.withStep n))).SafeRefines (smallStep (withReplies (H.withStep m))) ↔
      Submodel (H.withStep m).step (H.withStep n).step :=
  (safeRefines_iff ..).trans (Proofs.submodel_withReplies_iff H m n)

/-! ## Total computers and machines -/

variable (C : MaurerMachine.Computer) (T : MaurerMachine.Machine)

theorem computer_execution (w : List C.Op) (s t : C.State) :
    (∃ states, (lts (total C.step)).Execution (w, s) w ([], t) states) ↔ C.run w s = t := by
  simp [execution_iff]

theorem machine_execution (w : List T.A) (s t : T.State) :
    (∃ states, (lts (total T.step)).Execution (w, s) w ([], t) states) ↔ T.run w s = t := by
  simp [execution_iff]

@[simp] theorem run_totalReplies (w : List T.A) (s : T.State) (log : List Bool) :
    run (totalReplies T) w (s, log) =
      some (T.run w s, log ++ T.replies w s) := by
  have h := run_withReplies (MaurerUB.Machine.total T) w s log
  rw [MaurerUB.Machine.total_run, MaurerUB.Machine.total_replies] at h
  exact h

end Silmaril.Semantics.MaurerSemantics
