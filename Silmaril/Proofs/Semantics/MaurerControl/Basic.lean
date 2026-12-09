module

public import Silmaril.Semantics.MaurerControl.Defs
public import Silmaril.Semantics.MaurerWP.Partial.Thms

public section

namespace Silmaril.Semantics.MaurerControl.Proofs

open MaurerUB
universe u j
variable (H : Machine.{u}) {p : Tree H.A} {s : H.State} {r : Outcome H.A H.State}
variable {n : MaurerWP.Model H.computer.Op H.State}

theorem eval_action_iff (a : H.A) (next : Bool → Tree H.A) :
    eval H (.action a next) s = some r ↔ ∃ t q, H.step a s = some t ∧
      eval H (next (H.read a t)) t = some q ∧ Outcome.cons a (H.read a t) q = r := by
  simp [eval, Option.bind_eq_some_iff, Option.map_eq_some_iff]

theorem observations (e : eval H p s = some r) :
    H.run r.word s = some r.state ∧ H.replies r.word s = some r.replies := by
  induction p generalizing s r with
  | done => cases Option.some.inj e; exact ⟨rfl, rfl⟩
  | action a next ih =>
    obtain ⟨t, q, step, rest, rfl⟩ := (eval_action_iff H a next).mp e
    obtain ⟨run, replies⟩ := ih _ rest
    exact ⟨(MaurerWP.run_cons_some ..).mpr ⟨t, step, run⟩,
      by simp [Outcome.cons, Machine.replies, step, replies]⟩

theorem eval_total (T : MaurerMachine.Machine.{u}) (p : Tree T.A) (s : T.State) :
    ∃ r, eval (Machine.total T) p s = some r := by
  induction p generalizing s with
  | done => exact ⟨_, rfl⟩
  | action a next ih =>
    obtain ⟨q, e⟩ := ih (T.reply a s) (T.step a s)
    exact ⟨_, (eval_action_iff _ a next).mpr ⟨T.step a s, q, rfl, e, rfl⟩⟩

theorem eval_ofWord (w : List H.A) (s : H.State) :
    eval H (.ofWord w) s =
      (H.run w s).bind fun t => (H.replies w s).map fun bs => ⟨w, bs, t⟩ := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih =>
    simp only [Tree.ofWord, eval, Machine.run, MaurerWP.run_cons, Machine.replies]
    cases H.step a s with
    | none => rfl
    | some t =>
      simp only [Option.bind_some, ih, Machine.run]
      cases MaurerWP.run H.step w t <;> cases H.replies w t <;> rfl

theorem wp_ofWord (w : List H.A) (Q : H.State → Prop) (s : H.State) :
    (∃ r, eval H (.ofWord w) s = some r ∧ Q r.state) ↔ MaurerWP.wp H.step w Q s := by
  change _ ↔ ∃ t, H.run w s = some t ∧ Q t
  rw [eval_ofWord]
  cases e : H.replies w s with
  | none => rw [(H.replies_none_iff ..).mp e]; simp
  | some bs => cases H.run w s <;> simp

/-- Only defined transitions on the observed operation word need to transfer. -/
theorem replay (e : eval H p s = some r)
    (keep : ∀ a x t, MaurerWP.Visits H.computer.step (r.word.map H.op) s a x →
      H.computer.step a x = some t → n a x = some t) :
    eval (H.withStep n) p s = some r := by
  induction p generalizing s r with
  | done => exact e
  | action a next ih =>
    obtain ⟨t, q, step, rest, rfl⟩ := (eval_action_iff H a next).mp e
    have head := keep (H.op a) s t ((MaurerWP.visits_cons ..).mpr (.inl ⟨rfl, rfl⟩)) step
    have tail := ih (H.read a t) rest fun o x y v =>
      keep o x y ((MaurerWP.visits_cons ..).mpr (.inr ⟨t, step, v⟩))
    exact (eval_action_iff (H.withStep n) a next).mpr ⟨t, q, head, tail, rfl⟩

theorem eval_submodel_iff (h : MaurerWP.Submodel n H.computer.step) :
    eval (H.withStep n) p s = some r ↔ eval H p s = some r ∧
      MaurerWP.wp (H.withStep n).step r.word (fun _ => True) s := by
  constructor
  · intro e
    exact ⟨replay (H.withStep n) e (fun a x t _ => h a x t),
      r.state, (observations (H.withStep n) e).1, trivial⟩
  · rintro ⟨e, ok⟩
    obtain ⟨t, run, _⟩ := (MaurerWP.Partial.wp_ops (H.withStep n) ..).mp ok
    apply replay H e
    intro a x y v step
    obtain ⟨z, sub, ref⟩ := MaurerWP.visited_step h run v
    exact sub.trans (ref.symm.trans step)

variable {ι : Type j} (d : ι → Request H.A H.State) (sat : Satisfies H d)

theorem satisfies_iff_paths (h : MaurerWP.Submodel n H.computer.step) :
    Satisfies (H.withStep n) d ↔ MaurerWP.Satisfies (H.withStep n).step (paths H d sat) := by
  constructor
  · intro ok i
    obtain ⟨q, e, _⟩ := ok i
    obtain ⟨ref, run⟩ := (eval_submodel_iff H h).mp e
    have eq := Option.some.inj (ref.symm.trans (sat i).choose_spec.1)
    subst q
    exact run
  · intro ok i
    obtain ⟨ref, post⟩ := (sat i).choose_spec
    exact ⟨_, (eval_submodel_iff H h).mpr ⟨ref, ok i⟩, post⟩

end Silmaril.Semantics.MaurerControl.Proofs
