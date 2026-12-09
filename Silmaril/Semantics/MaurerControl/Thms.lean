module

public import Silmaril.Semantics.MaurerControl.Defs
public import Silmaril.Semantics.MaurerWP.Partial.Thms
import Silmaril.Proofs.Semantics.MaurerControl.Basic

/-! Strict tree execution and reduction to least models of reference words. -/

public section

namespace Silmaril.Semantics.MaurerControl

open MaurerUB MaurerWP.Partial
universe u j
variable (H : Machine.{u}) {p : Tree H.A} {s : H.State} {r : Outcome H.A H.State}
variable {n : MaurerWP.Model H.computer.Op H.State}

@[simp] theorem eval_done : eval H .done s = some ⟨[], [], s⟩ := rfl

/-- Only the continuation selected by the post-state reply must succeed. -/
theorem eval_action_iff (a : H.A) (next : Bool → Tree H.A) :
    eval H (.action a next) s = some r ↔ ∃ t q, H.step a s = some t ∧
      eval H (next (H.read a t)) t = some q ∧ Outcome.cons a (H.read a t) q = r :=
  Proofs.eval_action_iff H a next

theorem observations (e : eval H p s = some r) :
    H.run r.word s = some r.state ∧ H.replies r.word s = some r.replies :=
  Proofs.observations H e

theorem eval_total (T : MaurerMachine.Machine.{u}) (p : Tree T.A) (s : T.State) :
    ∃ r, eval (Machine.total T) p s = some r :=
  Proofs.eval_total T p s

/-- Recover both strict word observations, including failure. -/
theorem eval_ofWord (w : List H.A) (s : H.State) :
    eval H (.ofWord w) s =
      (H.run w s).bind fun t => (H.replies w s).map fun bs => ⟨w, bs, t⟩ :=
  Proofs.eval_ofWord H w s

theorem wp_ofWord (w : List H.A) (Q : H.State → Prop) (s : H.State) :
    (∃ r, eval H (.ofWord w) s = some r ∧ Q r.state) ↔ MaurerWP.wp H.step w Q s :=
  Proofs.wp_ofWord H w Q s

/-- Off the observed operation path the replacement table is unrestricted. -/
theorem replay (e : eval H p s = some r)
    (keep : ∀ a x t, MaurerWP.Visits H.computer.step (r.word.map H.op) s a x →
      H.computer.step a x = some t → n a x = some t) :
    eval (H.withStep n) p s = some r :=
  Proofs.replay H e keep

/-- Below the reference, mere definedness of the word forces the same path,
replies and final state. A successful submodel cannot take another branch. -/
theorem eval_submodel_iff (h : MaurerWP.Submodel n H.computer.step) :
    eval (H.withStep n) p s = some r ↔ eval H p s = some r ∧
      MaurerWP.wp (H.withStep n).step r.word (fun _ => True) s :=
  Proofs.eval_submodel_iff H h

variable {ι : Type j} (d : ι → Request H.A H.State)

theorem not_satisfies_of_ub (i : ι) (e : eval H (d i).tree (d i).start = none) :
    ¬ Satisfies H d := by
  intro ok
  obtain ⟨_, run, _⟩ := ok i
  rw [e] at run; cases run

theorem satisfies_mono (h : MaurerWP.Submodel n H.computer.step)
    (ok : Satisfies (H.withStep n) d) : Satisfies H d := by
  intro i
  obtain ⟨q, e, post⟩ := ok i
  exact ⟨q, ((eval_submodel_iff H h).mp e).1, post⟩

variable (sat : Satisfies H d)

theorem paths_word (i : ι) (e : eval H (d i).tree (d i).start = some r) :
    (paths H d sat i).word = r.word :=
  congrArg Outcome.word (Option.some.inj ((sat i).choose_spec.1.symm.trans e))

theorem satisfies_iff_paths (h : MaurerWP.Submodel n H.computer.step) :
    Satisfies (H.withStep n) d ↔ MaurerWP.Satisfies (H.withStep n).step (paths H d sat) :=
  Proofs.satisfies_iff_paths H d sat h

theorem satisfies_paths : MaurerWP.Satisfies H.step (paths H d sat) :=
  (satisfies_iff_paths H d sat (MaurerWP.Submodel.refl _)).mp sat

/-- The sufficient operation tables below a feasible reference form an interval. -/
theorem satisfies_iff (h : MaurerWP.Submodel n H.computer.step) :
    Satisfies (H.withStep n) d ↔
      MaurerWP.Submodel (leastMachine H (paths H d sat)).computer.step n :=
  (satisfies_iff_paths H d sat h).trans
    ((machine_satisfies_iff H _ h).trans (and_iff_right (satisfies_paths H d sat)))

/-- The lower bound alone guarantees identical outcomes on the whole family. -/
theorem eval_of_least (k : MaurerWP.Submodel (leastMachine H (paths H d sat)).computer.step n)
    (i : ι) :
    eval (H.withStep n) (d i).tree (d i).start = eval H (d i).tree (d i).start := by
  have e := (sat i).choose_spec.1
  exact (replay H e (fun a x t v step =>
    k a x t ((MaurerWP.restrict_step ..).mpr ⟨⟨i, v⟩, step⟩))).trans e.symm

theorem least_sufficient :
    let L := leastMachine H (paths H d sat)
    MaurerWP.Submodel L.computer.step H.computer.step ∧ Satisfies L d ∧
      ∀ m, MaurerWP.Submodel m H.computer.step → Satisfies (H.withStep m) d →
        MaurerWP.Submodel L.computer.step m := by
  have h := MaurerWP.least_submodel H.computer.step (opRequests H (paths H d sat))
  exact ⟨h, (satisfies_iff H d sat h).mpr (MaurerWP.Submodel.refl _),
    fun _ k => (satisfies_iff H d sat k).mp⟩

/-- The exact domain is a union of operation/input pairs, shared by all action aliases. -/
theorem least_defined (o : H.computer.Op) (x : H.State) :
    (∃ y, (leastMachine H (paths H d sat)).computer.step o x = some y) ↔
      MaurerWP.footprint H.computer.step (opRequests H (paths H d sat)) o x :=
  MaurerWP.least_defined ((satisfies_ops H _).mp (satisfies_paths H d sat)) o x

end Silmaril.Semantics.MaurerControl
