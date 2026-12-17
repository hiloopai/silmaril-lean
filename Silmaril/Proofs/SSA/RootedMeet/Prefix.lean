module

public import Silmaril.SSA.RootedMeet.Defs
import Silmaril.Proofs.SSA.RootedMeet.Walk

/-! Rooted prefixes along paths of compatible heaps. -/

public noncomputable section
namespace SSA.RootedMeet.Proofs

open Nom Ref SepAlg SSA.Std RecordBasis RecordObstruction BasePreservation.Visibility
open Relation (ReflTransGen)

variable {N : Type} {x a : N} {p q r : Heap N}

private theorem below_walk (h : Below x p q) (t : Walk p x a) : Walk q x a := by
  induction t with
  | refl => exact .refl
  | tail path step ih => exact ih.tail (h _ (reach_iff.mpr path) _ step)

theorem reachable (h : Below x p q) (t : Reachable {x} p a) : Reachable {x} q a :=
  reach_iff.mpr (below_walk h (reach_iff.mp t))

theorem below_trans (h : Below x p q) (k : Below x q r) : Below x p r :=
  fun a t v e => k a (reachable h t) v (h a t v e)

private theorem unallocated (e : q.val x = none) : Below x q p := by
  intro b u v l
  rcases (reach_iff.mp u).cases_head with rfl | ⟨k, hop, _⟩
  · simp [e] at l
  · simp [e] at hop

private def Agrees (x : N) (p q : Heap N) : Prop :=
  ∀ b, Walk p x b → ∀ v, p.val b = some v → q.val b = none ∨ q.val b = some v

-- If q has run out by the end of this finite walk, all its rooted cells are already in p.
private theorem ends_early (u : Walk p x a) (tip : q.val a = none) (h : Agrees x p q) :
    Below x q p := by
  induction u using ReflTransGen.head_induction_on with
  | refl => exact unallocated tip
  | @head i j e rest ih =>
    rcases h _ .refl _ e with miss | same
    · exact unallocated miss
    have more := ih (fun b t => h b (t.head e))
    intro k t v l
    rcases (reach_iff.mp t).cases_head with rfl | ⟨z, hop, path⟩
    · exact e.trans (same.symm.trans l)
    · have eq : j = z := Val.name.inj (Option.some.inj (same.symm.trans hop))
      subst z
      exact more k (reach_iff.mpr path) v l

private theorem comparable (h : Agrees x p q) : Below x p q ∨ Below x q p := by
  by_cases b : Below x p q
  · exact .inl b
  unfold Below at b
  push Not at b
  obtain ⟨k, t, v, l, ne⟩ := b
  have path := reach_iff.mp t
  exact .inr (ends_early path ((h k path v l).resolve_right ne) h)

variable [DecidableEq N]

private def outside (p q : Heap N) : Heap N :=
  ⟨p.dom \ q.dom, fun i => if i ∈ q.dom then none else p.val i, by
    intro i
    by_cases h : i ∈ q.dom <;> simp [h, p.hdom]⟩

theorem compatible_iff : Compatible p q ↔ ∀ i ∈ p.dom, i ∈ q.dom → p.val i = q.val i := by
  constructor
  · rintro ⟨_, _, _, a, b⟩ i hp hq
    obtain ⟨v, e⟩ := Option.ne_none_iff_exists'.mp ((p.hdom _).mp hp)
    obtain ⟨w, f⟩ := Option.ne_none_iff_exists'.mp ((q.hdom _).mp hq)
    exact e.trans ((Heap.join_val (join_comm a) e).symm.trans ((Heap.join_val (join_comm b) f).trans f.symm))
  · intro h
    have same : Heap.union (outside q p) p = Heap.union (outside p q) q := by
      apply Heap.ext_val
      funext i
      change (if i ∈ p.dom then none else q.val i).or (p.val i) =
        (if i ∈ q.dom then none else p.val i).or (q.val i)
      by_cases hp : i ∈ p.dom <;> by_cases hq : i ∈ q.dom
      · simp [hp, hq, h i hp hq]
      · simp [hp, hq, Heap.val_eq_none hq]
      · simp [hp, hq, Heap.val_eq_none hp]
      · simp [hp, hq, Heap.val_eq_none hp, Heap.val_eq_none hq]
    exact ⟨_, outside q p, outside p q, ⟨Finset.sdiff_disjoint, rfl⟩,
      ⟨Finset.sdiff_disjoint, same⟩⟩

variable {D : Set (Heap N)}

-- Keep an admitted lower bound while extending the path. No chain length is needed.
theorem common_prefix (hp : p ∈ D) (path : ReflTransGen (Edge D) p q) (x : N) :
    ∃ r ∈ D, Below x r p ∧ Below x r q := by
  induction path with
  | refl => exact ⟨p, hp, .refl _ _, .refl _ _⟩
  | @tail y z _ e ih =>
    obtain ⟨r, hr, left, right⟩ := ih
    have same : Agrees x r z := by
      intro b t v l
      by_cases hb : b ∈ z.dom
      · have k := right b (reach_iff.mpr t) v l
        exact .inr ((compatible_iff.mp e.2.2 b (Heap.mem_dom_of_eq_some k) hb).symm.trans k)
      · exact .inl (Heap.val_eq_none hb)
    rcases comparable same with rz | zr
    · exact ⟨r, hr, left, rz⟩
    · exact ⟨z, e.2.1, below_trans zr left, .refl _ _⟩

end SSA.RootedMeet.Proofs
