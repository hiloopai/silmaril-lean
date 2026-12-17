module

public import Silmaril.SSA.LoopConversion.Store.Write

/-! Invariant checks and the one-round equation for delaying stores. -/

public section
namespace SSA.LoopConversion.Store.Proofs

open Nom SepAlg Machine Designated.SC.Std
open scoped ProdAlg

variable {A X Y : Type} [DecidableEq A] [Infinite A] [Nominal A X] [Nominal A Y]
  {l : A} {w r : Heap A} {v : Val A} {s : Finset A} {x z : X} {value : X → Val A} {next : X → Y ⊕ X}

variable (hl : l ∈ s) (hv : FunSupports (↑s : Set A) value)
  (hn : FunSupports (↑s : Set A) next)

omit [Nominal A X] in
private theorem write_acts : Acts (StableAct (model A).Mt) (write l v x) :=
  Acts.node_intro (write_stable l v) (fun _ => Acts.ret _ _)

include hl hv in
theorem converter :
    Conversion (model A).Mt s (fun _ w => l ∈ w.dom)
      (fun x w => w.val l = some (value x)) (flush l value) := by
  refine ⟨?_, fun _ => write_acts, fun _ _ h => (write_confined h).2,
    fun _ _ _ => write_ends, ?_⟩
  · intro π hp x
    unfold flush
    rw [smul_write, hp _ hl, hv π hp]
  · intro x w z r h ex
    obtain ⟨rfl, rfl⟩ := (write_exit h).mp ex
    simp [Heap.set_val]

include hl hv hn

theorem deferred_body :
    Body (model A).Mt s (fun _ w => l ∈ w.dom) (deferred l value next) := by
  constructor
  · intro π hp x
    unfold deferred
    rw [← hn π hp x]
    cases next x with
    | inl y =>
      change π • write l (value x) (.inl y : Y ⊕ X) = write l (value (π • x)) (.inl (π • y))
      rw [smul_write, hp _ hl, hv π hp]
      rfl
    | inr t => exact Tree.smul_ret π _
  · intro x
    unfold deferred
    cases next x with
    | inl => exact write_acts
    | inr => exact Acts.ret _ _
  · intro x w h
    unfold deferred
    cases next x with
    | inl => exact (write_confined h).2
    | inr => exact not_faults_ret _
  · intro x w z r h ex
    unfold deferred at ex
    cases step : next x <;> rw [step] at ex
    · cases ((write_exit h).mp ex).1
    · rw [((exits_ret_iff _).mp ex).2.2]
      exact h

theorem eager_body :
    Body (model A).Mt s (fun x w => w.val l = some (value x)) (eager l value next) := by
  constructor
  · intro π hp x
    unfold eager
    rw [← hn π hp x]
    cases next x with
    | inl y => exact Tree.smul_ret π _
    | inr t =>
      change π • write l (value t) (.inr t : Y ⊕ X) = write l (value (π • t)) (.inr (π • t))
      rw [smul_write, hp _ hl, hv π hp]
      rfl
  · intro x
    unfold eager
    cases next x with
    | inl => exact Acts.ret _ _
    | inr => exact write_acts
  · intro x w h
    unfold eager
    cases next x with
    | inl => exact not_faults_ret _
    | inr => exact (write_confined (Heap.mem_dom_of_eq_some h)).2
  · intro x w z r h ex
    unfold eager at ex
    cases step : next x <;> rw [step] at ex
    · cases ((exits_ret_iff _).mp ex).2.1
    · obtain ⟨eq, rfl⟩ := (write_exit (Heap.mem_dom_of_eq_some h)).mp ex
      cases eq
      simp [Heap.set_val]

private theorem eager_after (h : l ∈ w.dom) (u : Y ⊕ X) :
    (model A).Mt.Exits (Tree.bind (flush l value x) (eager l value next)) w ∅ u r ↔
    (model A).Mt.Exits (eager l value next x) (w.set l (value x)) ∅ u r := by
  have k := converter hl hv
  have b := eager_body hl hv hn
  rw [bind_exit mt_equivariant (k.support.apply x) b.support (k.actions x) b.actions]
  constructor
  · rintro ⟨_, _, ex, tail⟩
    obtain ⟨eq, eq'⟩ := (write_exit h).mp ex
    rwa [eq, eq'] at tail
  · exact fun t => ⟨x, _, (write_exit h).mpr ⟨rfl, rfl⟩, t⟩

private theorem round_exit (h : l ∈ w.dom) (u : Y ⊕ X) :
    (model A).Mt.Exits (Tree.bind (deferred l value next x) (hat (flush l value))) w ∅ u r ↔
    (model A).Mt.Exits (Tree.bind (flush l value x) (eager l value next)) w ∅ u r := by
  have a := deferred_body hl hv hn
  have k := converter hl hv
  rw [eager_after hl hv hn h u]
  have h' : l ∈ (w.set l (value x)).dom := by simp
  cases u with
  | inl y =>
    rw [square_done mt_equivariant a k]
    unfold eager deferred
    cases next x <;> simp [write_exit h, write_exit h', exits_ret_iff]
  | inr z =>
    rw [square_more mt_equivariant a k]
    unfold eager deferred
    cases next x with
    | inl y => simp [write_exit h, exits_ret_iff]
    | inr j =>
      simp [exits_ret_iff, flush, write_exit h, write_exit h', Std.set_set]

theorem square (h : l ∈ w.dom) :
    Pool.EquivRet (model A).Mt (thr A).sem (s ∪ supp x ∪ supp w)
      (Tree.thrF (Tree.bind (deferred l value next x) (hat (flush l value))))
      (Tree.thrF (Tree.bind (flush l value x) (eager l value next))) (w, emp) := by
  have a := deferred_body hl hv hn
  have b := eager_body hl hv hn
  have k := converter hl hv
  have sa := support_bind a.support (hat_support k)
  have sb := support_bind k.support b.support
  have ha := square_safe (x := x) mt_equivariant a k h
  have hb := prefix_safe (x := x) mt_equivariant k h b.actions b.safe
  constructor
  · refine (below_iff bridge sa sb ha hb).mpr ⟨fun y _ => (round_exit hl hv hn h y).mp, ?_⟩
    intro div
    have bad := (square_div mt_equivariant a k h).mp div
    unfold deferred at bad
    cases e : next x <;> rw [e] at bad
    · exact (write_ends bad).elim
    · exact (not_diverges_ret _ bad).elim
  · refine (below_iff bridge sb sa hb ha).mpr ⟨fun y _ => (round_exit hl hv hn h y).mpr, ?_⟩
    intro div
    rcases (bind_div mt_equivariant (k.support.apply x) b.support (k.actions x)).mp div with
      bad | ⟨j, _, _, bad⟩
    · exact (write_ends bad).elim
    · unfold eager at bad
      cases e : next j <;> rw [e] at bad
      · exact (not_diverges_ret _ bad).elim
      · exact (write_ends bad).elim

theorem delay (h : l ∈ w.dom) :
    Pool.EquivRet (model A).Mt (thr A).sem (s ∪ supp x ∪ supp w)
      (Tree.thrF (Tree.dagger (deferred l value next) x))
      (Tree.thrF (Tree.bind (flush l value x) (Tree.dagger (eager l value next)))) (w, emp) :=
  simulation bridge (deferred_body hl hv hn) (eager_body hl hv hn) (converter hl hv)
    (fun _ _ h => square hl hv hn h) (fun _ _ h => write_one h) h

end SSA.LoopConversion.Store.Proofs
