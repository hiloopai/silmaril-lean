module

public import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Traces.Outcomes

public section

namespace Silmaril.MLIRSSA.Ordered.Loops.Traces.Proofs

open Silmaril.SSA.RVSDG (Dialect)
open _root_.SSA (Tree)
open SSA.TypeModel (Reach)
open Cslib (LTS)

variable {V : Type} {D : Dialect.{0,0} V PUnit} (M : Model D) {X Y : Type}

theorem step_node {a : Request M} {k : Reply M a → Tree (Reply M) X} {e : Event M}
    {u : Tree (Reply M) X} (h : (treeLTS M X).Tr (Tree.node a k) e u) :
    ∃ r ∈ allowed M a, e = ⟨a, r⟩ ∧ k r = u := by
  rcases e with ⟨b, r⟩
  obtain ⟨f, eq, ok, rfl⟩ := h
  have e : a = b := Tree.node_act_inj eq
  subst b
  exact ⟨r, ok, rfl, congrFun (Tree.node_inj eq) r⟩

private theorem not_bot {t : Tree (Reply M) X} {x : X} (h : x ∈ outputs M t) : t ≠ ⊥ := by
  rintro rfl
  obtain ⟨es, h⟩ := h
  cases es with
  | nil => exact Tree.bot_ne_ret x h.nil_eq
  | cons =>
    obtain ⟨_, ⟨k, e, _⟩, _⟩ := LTS.MTr.cons_iff.mp h
    exact Tree.bot_ne_node _ k e

theorem outputs_ret (x : X) : outputs M (Tree.ret x) = {x} := by
  ext y
  constructor
  · rintro ⟨es, h⟩
    cases es with
    | nil => exact (Tree.ret_inj h.nil_eq).symm
    | cons =>
      obtain ⟨_, ⟨k, e, _⟩, _⟩ := LTS.MTr.cons_iff.mp h
      exact (Tree.ret_ne_node x _ k e).elim
  · rintro rfl
    exact ⟨[], .refl⟩

theorem outputs_op (a : Request M) : outputs M (Tree.op a) = allowed M a := by
  ext r
  constructor
  · rintro ⟨es, h⟩
    cases es with
    | nil => exact (Tree.ret_ne_node r a _ h.nil_eq.symm).elim
    | cons =>
      obtain ⟨_, step, path⟩ := LTS.MTr.cons_iff.mp h
      obtain ⟨u, ok, _, rfl⟩ := step_node M step
      have eq : r ∈ outputs M (Tree.ret u) := ⟨_, path⟩
      rw [outputs_ret, Set.mem_singleton_iff] at eq
      exact eq.symm ▸ ok
  · intro ok
    exact ⟨[⟨a, r⟩], .stepL ⟨_, rfl, ok, rfl⟩ .refl⟩

private theorem split_path {t : Tree (Reply M) X} {k : X → Tree (Reply M) Y}
    {es : Trace M} {y : Y} (h : (treeLTS M Y).MTr (Tree.bind t k) es (Tree.ret y)) :
    ∃ x pre post, (treeLTS M X).MTr t pre (Tree.ret x) ∧
      (treeLTS M Y).MTr (k x) post (Tree.ret y) ∧ es = pre ++ post := by
  rcases Tree.cases t with rfl | ⟨x, rfl⟩ | ⟨a, f, rfl⟩
  · rw [Tree.bot_bind] at h
    exact (not_bot M ⟨es, h⟩ rfl).elim
  · rw [Tree.ret_bind] at h
    exact ⟨x, [], es, .refl, h, rfl⟩
  · rw [Tree.bind_node] at h
    cases es with
    | nil => exact (Tree.ret_ne_node y a _ h.nil_eq.symm).elim
    | cons e es =>
      obtain ⟨_, step, path⟩ := LTS.MTr.cons_iff.mp h
      obtain ⟨r, ok, rfl, rfl⟩ := step_node M step
      obtain ⟨x, pre, post, before, after, eq⟩ := split_path path
      exact ⟨x, ⟨a, r⟩ :: pre, post, .stepL ⟨f, rfl, ok, rfl⟩ before, after, congrArg _ eq⟩
termination_by es.length

theorem outputs_bind (t : Tree (Reply M) X) (k : X → Tree (Reply M) Y) :
    outputs M (Tree.bind t k) = {y | ∃ x ∈ outputs M t, y ∈ outputs M (k x)} := by
  ext y
  constructor
  · rintro ⟨es, h⟩
    obtain ⟨x, pre, post, before, after, _⟩ := split_path M h
    exact ⟨x, ⟨pre, before⟩, post, after⟩
  · rintro ⟨x, ⟨pre, before⟩, post, after⟩
    have sim : (treeLTS M X).IsSimulationMap (treeLTS M Y) (fun u => Tree.bind u k) := by
      rintro _ e _ ⟨f, rfl, ok, rfl⟩
      exact ⟨_, Tree.bind_node _ f k, ok, rfl⟩
    have path := sim.sim_trace before
    rw [Tree.ret_bind] at path
    exact ⟨pre ++ post, LTS.MTr.comp _ path after⟩

variable {f : X → Tree (Reply M) (Y ⊕ X)}

/-- Skip finitely many silent rounds by leastness. Every remaining
restart on a returning path consumes at least one event. -/
private theorem reach_of_path {x : X} {y : Y} {es : Trace M}
    (h : (treeLTS M Y).MTr (Tree.dagger f x) es (Tree.ret y)) :
    Reach (fun p => outputs M (f p)) x y := by
  obtain ⟨z, path, stop, eq⟩ := Tree.dagger_ne_bot (not_bot M ⟨es, h⟩)
  rw [eq, Tree.dagger_fix] at h
  obtain ⟨r, pre, post, before, after, split⟩ := split_path M h
  have endPath : Reach (fun p => outputs M (f p)) z y := by
    cases r with
    | inl v =>
      have hit : y ∈ outputs M (Tree.ret v) := ⟨post, after⟩
      rw [outputs_ret, Set.mem_singleton_iff] at hit
      subst v
      exact .done ⟨pre, before⟩
    | inr p =>
      have ne : pre ≠ [] := fun e => stop p (e ▸ before).nil_eq
      have lt : post.length < es.length := by
        rw [split, List.length_append]
        exact Nat.lt_add_of_pos_left (List.length_pos_iff.mpr ne)
      exact .step ⟨pre, before⟩ (reach_of_path after)
  clear stop eq h before
  induction path with
  | refl => exact endPath
  | step h _ ih => exact .step ⟨[], h ▸ .refl⟩ (ih endPath)
termination_by es.length

theorem outputs_dagger (f : X → Tree (Reply M) (Y ⊕ X)) (x : X) :
    outputs M (Tree.dagger f x) = {y | Reach (fun p => outputs M (f p)) x y} := by
  ext y
  constructor
  · rintro ⟨es, h⟩
    exact reach_of_path M h
  · intro h
    induction h with
    | done h =>
      rw [Tree.dagger_fix, outputs_bind]
      exact ⟨_, h, [], .refl⟩
    | step h _ ih =>
      rw [Tree.dagger_fix, outputs_bind]
      exact ⟨_, h, ih⟩

end Silmaril.MLIRSSA.Ordered.Loops.Traces.Proofs
