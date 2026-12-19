module

public import Silmaril.SSA.FeedbackMeet.Overlap.Defs
import Silmaril.SSA.SchedulerRecords.Observable.Thms

/-! # The same heap supports both a return and an infinite run

Neel Krishnaswami wrote the *ssa-v2* calculus and proposed binary label meet.
Independent Silmaril proofs. See `NOTICES/KrishnaswamiSSA` and
`docs/ssa/ssa-v2/comparisons/feedback-meet.md`.
-/

public section
namespace SSA.FeedbackMeet.Overlap.Proofs

open Ref SSA.Std HeapTypicality RecordBasis.Example Cycles
local notation "I" => model ℕ
open Nom

private theorem em : (model ℕ).M.Equivariant := Machine.withGhost_equivariant equivariant
private theorem ni : (model ℕ).M.NoInvent := Machine.withGhost_noInvent noInvent Heap.w1

private theorem taken {p : Bool → RTm I [] Open (.lab Key)} (b : Bool) {x : ℕ} {w : Heap ℕ}
    {y : (model ℕ).lab Open}
    (h : (model ℕ).M.ExitsTo ((p b).den () x) w (Res.mk ∅ (y, w))) :
    (model ℕ).M.ExitsTo ((SchedulerRecords.choose p).den () x) w (Res.mk ∅ (y, w)) :=
  (SchedulerRecords.choice_events p () x w (o := some (Res.mk ∅ (y, w)))).mpr ⟨b, h⟩

private theorem send (i : Bool) (x : ℕ) (w : Heap ℕ) {y : (model ℕ).lab Open}
    {a : (model ℕ).lab State}
    (h : (model ℕ).M.ExitsTo (recur.den () x) w (Res.mk ∅ (y, w)))
    (h' : (RTm.pair ports (.snd .stoup) : RTm I [] (.prod Key State) (.lab Open)).den () y =
      Tree.ret (.inr a)) :
    (model ℕ).M.ExitsTo ((step i).den () (.inl x)) w (Res.mk ∅ (.inr a, w)) := by
  let u : RTm I [] (.prod Key State) (.lab Open) := .pair ports (.snd .stoup)
  have go : (model ℕ).M.ExitsTo (u.den () y) w (Res.mk ∅ (.inr a, w)) := by
    rw [show u.den () y = _ from h']
    exact ⟨_, _, _, .ret _ _, rfl⟩
  have run := Machine.ExitsTo.bind em ni (u.funSupports_den ()) h (Finset.disjoint_empty_left _) go
  rwa [Res.nu_empty] at run

theorem back (i : Bool) (x : ℕ) (w : Heap ℕ) :
    (model ℕ).M.ExitsTo ((step i).den () (.inl x)) w (Res.mk ∅ (.inr (.inl x), w)) := by
  refine send i x w (y := .inr (.inl x)) ?_ rfl
  exact taken false ⟨_, _, _, .ret _ _, rfl⟩

theorem jump (i a : Bool) (x : ℕ) (w : Heap ℕ) :
    (model ℕ).M.ExitsTo ((step i).den () (.inl x)) w
      (Res.mk ∅ (.inr (.inr (if a then .inr x else .inl x)), w)) := by
  cases a
  · refine send i x w (y := .inl (.inr (.inl (.inr (.inl x))))) ?_ rfl
    exact taken true (taken false ⟨_, _, _, .ret _ _, rfl⟩)
  · refine send i x w (y := .inl (.inr (.inr (.inr (.inr x))))) ?_ rfl
    exact taken true (taken true ⟨_, _, _, .ret _ _, rfl⟩)

private theorem unit_seed (i : Bool) (x : (model ℕ).lab State) :
    (loop i).den () x = Tree.dagger ((step i).den ()) x := Tree.bind_ret _

theorem diverges (i : Bool) (x : ℕ) (w : Heap ℕ) :
    (model ℕ).M.Diverges ((loop i).den () (.inl x)) w := by
  rw [unit_seed]
  apply Machine.LoopDiverges.diverges em ((step i).funSupports_den ()) (Finset.Subset.refl _)
  refine ⟨fun y _ => y = .inl x, rfl, ?_⟩
  rintro _ v rfl
  obtain ⟨_, _, _, ret, eq⟩ := back i x v
  obtain ⟨B, y, z, run, same, fresh⟩ := ret.exists_rep_disjoint em (supp (𝔸 := ℕ) (() : (model ℕ).env []))
  obtain ⟨a, b⟩ := Prod.mk.inj (Res.eq_of_mk_eq_mk_empty (eq.trans same).symm).1
  subst y
  subst z
  exact .inr ⟨B, _, _, run, fresh, rfl⟩

theorem returns (i : Bool) (x : ℕ) (w : Heap ℕ) :
    (model ℕ).M.ExitsTo ((loop i).den () (.inl x)) w (Res.mk ∅ (x, w)) := by
  rw [unit_seed]
  let y : (model ℕ).lab State := .inr (if i then .inr x else .inl x)
  let c : (model ℕ).lab State → (model ℕ).T ((model ℕ).lab Key ⊕ (model ℕ).lab State) := (step i).den ()
  have now : c y = Tree.ret (.inl x) := by
    cases i <;> exact Tree.ret_bind _ _
  have done : Tree.dagger c y = Tree.ret x := by rw [Tree.dagger_fix, now, Tree.ret_bind]; rfl
  have last : (model ℕ).M.ExitsTo (Tree.dagger c y) w (Res.mk ∅ (x, w)) := by
    rw [done]
    exact ⟨_, _, _, .ret _ _, rfl⟩
  have run := Machine.ExitsTo.bind em ni ((step i).funSupports_den ()).resume (jump i i x w)
    (Finset.disjoint_empty_left _) last
  rw [Tree.dagger_fix]
  rwa [Res.nu_empty] at run

end SSA.FeedbackMeet.Overlap.Proofs
