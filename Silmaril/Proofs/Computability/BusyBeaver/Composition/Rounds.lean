module

public import Silmaril.Computability.BusyBeaver.Composition.Defs
import Silmaril.Computability.BusyBeaver.Thms
import Silmaril.Proofs.Computability.BusyBeaver.Composition.Simulation

public section

namespace Silmaril.Computability.BusyBeaver.Composition.Proofs

open Turing Function

variable {Q R A B : Type} [Inhabited A] [Inhabited B]

private def leftView (c : Cfg Q R A B) : Option (Q × Tape A) :=
  c.var.left.map fun (q, a) =>
    (q, ⟨a, ListBlank.mk ((c.stk (false, false)).map Prod.fst),
            ListBlank.mk ((c.stk (false, true)).map Prod.fst)⟩)

private def rightView (c : Cfg Q R A B) : Option (R × Tape B) :=
  c.var.right.map fun (q, b) =>
    (q, ⟨b, ListBlank.mk ((c.stk (true, false)).map Prod.snd),
            ListBlank.mk ((c.stk (true, true)).map Prod.snd)⟩)

private def erase {X G : Type} [Inhabited G] (c : Config X G) : X × Tape G :=
  (c.state, c.tape)

private def localStep {X G : Type} [Inhabited G] (m : Machine X G) (c : X × Tape G) :
    Option (X × Tape G) :=
  (m.transition c.1 c.2.head).map fun i => (i.target, (c.2.write i.write).move i.move)

private theorem step_erase {X G : Type} [Inhabited G] (m : Machine X G) (c : Config X G) :
    (m.step c).map erase = localStep m (erase c) := by
  cases h : m.transition c.state c.tape.head <;> simp [Machine.step, localStep, erase, h]

@[simp] private theorem stackHead {G H : Type} [Inhabited G] (f : H → G) (l : List H) :
    (l.head?.map f).getD default = (l.map f).headI := by
  cases l <;> rfl

private theorem round_views (m : Machine Q A) (n : Machine R B) (c : Cfg Q R A B) :
    let d := TM2.stepAux (round m n) c.var c.stk
    d.l = some () ∧
      leftView d = (leftView c).bind (localStep m) ∧
      rightView d = (rightView c).bind (localStep n) := by
  rcases c with ⟨label, ⟨left, right⟩, stk⟩
  cases left with
  | none =>
    cases right with
    | none => simp [round, attempt, leftView, rightView]
    | some r =>
      rcases r with ⟨r, b⟩
      rcases hr : n.transition r b with - | ⟨w, d, t⟩
      · simp [round, attempt, leftView, rightView, localStep, hr]
      · cases d <;> simp [round, attempt, leftView, rightView, localStep, hr,
          Tape.move, ListBlank.cons_mk, Function.update]
  | some l =>
    rcases l with ⟨q, a⟩
    rcases hm : m.transition q a with - | ⟨w, d, t⟩
    all_goals
      cases right with
      | none =>
        try cases d
        all_goals simp [round, attempt, leftView, rightView, localStep, hm,
          Tape.move, ListBlank.cons_mk, Function.update]
      | some r =>
        rcases r with ⟨r, b⟩
        rcases hn : n.transition r b with - | ⟨w', d', t'⟩
        all_goals
          try cases d
          all_goals try cases d'
          all_goals simp [round, attempt, leftView, rightView, localStep, hm, hn,
            Tape.move, ListBlank.cons_mk, Function.update]

variable [Inhabited Q] [Inhabited R]

private def roundCfg (m : Machine Q A) (n : Machine R B) : Nat → Cfg Q R A B
  | 0 => initial
  | k + 1 =>
    let c := roundCfg m n k
    TM2.stepAux (round m n) c.var c.stk

private theorem roundCfg_label (m : Machine Q A) (n : Machine R B) (i : Nat) :
    (roundCfg m n i).l = some () := by
  cases i with
  | zero => rfl
  | succ i => exact (round_views m n (roundCfg m n i)).1

private theorem roundCfg_views (m : Machine Q A) (n : Machine R B) (i : Nat) :
    leftView (roundCfg m n i) = (m.runFrom i Machine.initial).map erase ∧
    rightView (roundCfg m n i) = (n.runFrom i Machine.initial).map erase := by
  induction i with
  | zero => exact ⟨rfl, rfl⟩
  | succ i ih =>
    obtain ⟨_, hl, hr⟩ := round_views m n (roundCfg m n i)
    constructor
    · rw [roundCfg, hl, ih.1, m.runFrom_succ_last]
      cases m.runFrom i Machine.initial with
      | none => rfl
      | some c => exact (step_erase m c).symm
    · rw [roundCfg, hr, ih.2, n.runFrom_succ_last]
      cases n.runFrom i Machine.initial with
      | none => rfl
      | some c => exact (step_erase n c).symm

private def accepts (g : Gate) (m : Machine Q A) (n : Machine R B) (i : Nat) : Bool :=
  g.accept (m.runFrom i Machine.initial).isNone (n.runFrom i Machine.initial).isNone

private theorem roundCfg_accepts (g : Gate) (m : Machine Q A) (n : Machine R B) (i : Nat) :
    g.accept (roundCfg m n i).var.left.isNone (roundCfg m n i).var.right.isNone =
      accepts g m n i := by
  have hl := congrArg Option.isNone (roundCfg_views m n i).1
  have hr := congrArg Option.isNone (roundCfg_views m n i).2
  simp [leftView] at hl
  simp [rightView] at hr
  simp [accepts, hl, hr]

private theorem step_at_round (g : Gate) (m : Machine Q A) (n : Machine R B) (i : Nat) :
    TM2.step (tm2 g m n) (roundCfg m n i) =
      if accepts g m n i then some { roundCfg m n i with l := none }
      else some (roundCfg m n (i + 1)) := by
  have hl := roundCfg_label m n i
  have ha := roundCfg_accepts g m n i
  rw [roundCfg]
  generalize roundCfg m n i = c at hl ha ⊢
  rcases c with ⟨label, v, s⟩
  change label = some () at hl
  subst label
  change g.accept v.left.isNone v.right.isNone = accepts g m n i at ha
  rw [← ha]
  cases e : g.accept v.left.isNone v.right.isNone <;> simp [tm2, e]

private theorem run_succ (g : Gate) (m : Machine Q A) (n : Machine R B) (i : Nat) :
    run g m n (i + 1) = (run g m n i).bind (TM2.step (tm2 g m n)) := by
  simp [run, iterate_succ_apply']

private theorem run_live (g : Gate) (m : Machine Q A) (n : Machine R B) (i : Nat) :
    (run g m n i).any (fun c => c.l.isSome) = true →
      run g m n i = some (roundCfg m n i) := by
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    rw [run_succ]
    intro h
    have hprev : (run g m n i).any (fun c => c.l.isSome) = true := by
      rcases e : run g m n i with - | ⟨label, v, s⟩
      · simp [e] at h
      · cases label with
        | none => simp [e] at h
        | some => rfl
    rw [ih hprev, Option.bind, step_at_round] at h ⊢
    cases e : accepts g m n i <;> simp [e] at h ⊢

private theorem run_not_live_succ (g : Gate) (m : Machine Q A) (n : Machine R B) (i : Nat)
    (h : haltedBy g m n i) : run g m n (i + 1) = none := by
  rw [run_succ]
  rcases e : run g m n i with - | ⟨label, v, s⟩
  · rfl
  · cases label <;> simp_all [haltedBy]

private theorem accepts_mono (g : Gate) (m : Machine Q A) (n : Machine R B)
    {i j : Nat} (h : i ≤ j) (ha : accepts g m n i = true) :
    accepts g m n j = true := by
  have ml : (m.runFrom i Machine.initial).isNone = true →
      (m.runFrom j Machine.initial).isNone = true := by
    simpa using m.runFrom_none_of_le (c := Machine.initial) h
  have nr : (n.runFrom i Machine.initial).isNone = true →
      (n.runFrom j Machine.initial).isNone = true := by
    simpa using n.runFrom_none_of_le (c := Machine.initial) h
  cases g with
  | both => simpa [accepts, Gate.accept] using (And.imp ml nr) (by simpa [accepts, Gate.accept] using ha)
  | either => simpa [accepts, Gate.accept] using (Or.imp ml nr) (by simpa [accepts, Gate.accept] using ha)

private theorem haltedBy_succ (g : Gate) (m : Machine Q A) (n : Machine R B) (i : Nat) :
    haltedBy g m n (i + 1) ↔ accepts g m n i = true := by
  have observed (i : Nat) (h : run g m n i = some (roundCfg m n i)) :
      haltedBy g m n (i + 1) ↔ accepts g m n i = true := by
    unfold haltedBy
    rw [run_succ, h, Option.bind, step_at_round]
    cases accepts g m n i <;> simp [roundCfg_label]
  induction i with
  | zero => exact observed 0 rfl
  | succ i ih =>
    by_cases h : haltedBy g m n (i + 1)
    · exact iff_of_true (by simp [haltedBy, run_not_live_succ g m n _ h])
        (accepts_mono g m n (Nat.le_succ _) (ih.mp h))
    · exact observed _ (run_live g m n _ (Bool.eq_true_of_not_eq_false h))

theorem both_haltedBy (m : Machine Q A) (n : Machine R B) (i : Nat) :
    haltedBy .both m n (i + 1) ↔
      m.runFrom i Machine.initial = none ∧ n.runFrom i Machine.initial = none := by
  rw [haltedBy_succ]
  simp [accepts, Gate.accept]

theorem either_haltedBy (m : Machine Q A) (n : Machine R B) (i : Nat) :
    haltedBy .either m n (i + 1) ↔
      m.runFrom i Machine.initial = none ∨ n.runFrom i Machine.initial = none := by
  rw [haltedBy_succ]
  simp [accepts, Gate.accept]

theorem tm2_dom_iff_exists_deadline (g : Gate) (m : Machine Q A) (n : Machine R B) :
    (TM2.eval (tm2 g m n) (false, false) []).Dom ↔ ∃ i, haltedBy g m n (i + 1) := by
  change (StateTransition.eval (TM2.step (tm2 g m n)) (initial : Cfg Q R A B)).Dom ↔ _
  rw [eval_dom_iff_iter_none]
  change (∃ k, run g m n k = none) ↔ _
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, by simp [haltedBy, run_succ, hi]⟩
  · rintro ⟨i, hi⟩
    exact ⟨i + 2, run_not_live_succ g m n (i + 1) hi⟩

theorem both_dom (m : Machine Q A) (n : Machine R B) :
    (TM2.eval (tm2 .both m n) (false, false) []).Dom ↔ m.haltTime.Dom ∧ n.haltTime.Dom := by
  simp only [tm2_dom_iff_exists_deadline, both_haltedBy, Machine.haltTime,
    haltTimeFrom_dom_iff_runFrom_none]
  constructor
  · rintro ⟨i, hm, hn⟩
    exact ⟨⟨i, hm⟩, ⟨i, hn⟩⟩
  · rintro ⟨⟨i, hm⟩, ⟨j, hn⟩⟩
    exact ⟨max i j, m.runFrom_none_of_le (Nat.le_max_left ..) hm,
      n.runFrom_none_of_le (Nat.le_max_right ..) hn⟩

theorem either_dom (m : Machine Q A) (n : Machine R B) :
    (TM2.eval (tm2 .either m n) (false, false) []).Dom ↔ m.haltTime.Dom ∨ n.haltTime.Dom := by
  simp only [tm2_dom_iff_exists_deadline, either_haltedBy, Machine.haltTime,
    haltTimeFrom_dom_iff_runFrom_none, exists_or]

end Silmaril.Computability.BusyBeaver.Composition.Proofs
