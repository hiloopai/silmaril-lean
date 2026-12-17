module

public import Silmaril.SSA.RootedMeet.Defs
import Silmaril.Proofs.SSA.RootedMeet.Walk
import Silmaril.Proofs.SSA.RootedMeet.Prefix

/-! Freshen all keys outside the reachable part of one heap at once. -/

public noncomputable section
namespace SSA.RootedMeet.Proofs

open Nom Ref SepAlg SSA.Std RecordBasis RecordObstruction BasePreservation.Visibility
open Relation (ReflTransGen)

variable {N : Type} {x i : N} {p q r : Heap N}

variable [DecidableEq N]

theorem below_smul (π : FinPerm N) (h : Below x p q) : Below (π x) (π • p) (π • q) := by
  intro a walk v l
  have t := reach_smul π⁻¹ walk
  have e := rename_value π⁻¹ l
  rw [inv_smul_smul, FinPerm.inv_apply_self] at t
  rw [inv_smul_smul] at e
  simpa using rename_value π (h _ t _ e)

/-- The root and all pointer targets reachable from it, including an unallocated final tip. -/
private def fixed (x : N) (r : Heap N) : Finset N := by
  classical exact (insert x r.rng).filter (Walk r x)

private theorem mem_fixed : i ∈ fixed x r ↔ Walk r x i := by
  classical
  rw [fixed, Finset.mem_filter, and_iff_right_iff_imp]
  intro u
  cases u with
  | refl => exact Finset.mem_insert_self ..
  | tail _ e => exact Finset.mem_insert_of_mem (Heap.mem_rng.mpr ⟨_, e⟩)

private theorem rename_compatible (π : FinPerm N)
    (fix : ∀ a ∈ fixed x r, π a = a)
    (off : Disjoint ((r.dom \ fixed x r).map π.toEmbedding) p.dom)
    (h : Below x r p) : Compatible (π • r) p := by
  apply compatible_iff.mpr
  intro a k l
  rw [Heap.smul_dom, Finset.mem_map] at k
  obtain ⟨b, hb, rfl⟩ := k
  change (π • r).val (π b) = p.val (π b)
  have bf : b ∈ fixed x r := by
    by_contra no
    exact Finset.disjoint_left.mp off (Finset.mem_map.mpr ⟨b, Finset.mem_sdiff.mpr ⟨hb, no⟩, rfl⟩) l
  obtain ⟨v, e⟩ := Option.ne_none_iff_exists'.mp ((r.hdom b).mp hb)
  have path := mem_fixed.mp bf
  have eq : π • v = v := by
    cases v with
    | num n => rfl
    | name y => exact congrArg Val.name (fix y (mem_fixed.mpr (path.tail e)))
  rw [rename_value π e, eq, fix b bf, h b (reach_iff.mpr path) v e]

variable {D : Set (Heap N)} [Infinite N]

theorem move_common_prefix (left : Below x r p) (right : Below x r q) :
    ∃ π : FinPerm N, (∀ a, Reachable {x} r a → π a = a) ∧
      Compatible (π • r) p ∧ Compatible (π • r) q := by
  obtain ⟨π, fix, off⟩ :=
    exists_fresh_perm (r.dom \ fixed x r) (fixed x r) (p.dom ∪ q.dom) Finset.sdiff_disjoint
  exact ⟨π, fun a h => fix a (mem_fixed.mpr (reach_iff.mp h)),
    rename_compatible π fix (off.mono_right Finset.subset_union_left) left,
    rename_compatible π fix (off.mono_right Finset.subset_union_right) right⟩

theorem via_prefix (stable : ∀ (π : FinPerm N), π x = x → ∀ r ∈ D, π • r ∈ D)
    (hp : p ∈ D) (hq : q ∈ D) (hr : r ∈ D) (a : Below x r p) (b : Below x r q) :
    ∃ t, Edge D p t ∧ Edge D t q := by
  obtain ⟨π, fix, ⟨w, f, g, jf, jg⟩, k⟩ := move_common_prefix a b
  have ht := stable π (fix x (reach_iff.mpr .refl)) r hr
  exact ⟨_, ⟨hp, ht, w, g, f, jg, jf⟩, ht, hq, k⟩

theorem path_iff_two (stable : ∀ (π : FinPerm N), π x = x → ∀ r ∈ D, π • r ∈ D)
    (hp : p ∈ D) (hq : q ∈ D) :
    ReflTransGen (Edge D) p q ↔ ∃ r, Edge D p r ∧ Edge D r q := by
  constructor
  · intro h
    obtain ⟨r, hr, a, b⟩ := common_prefix hp h x
    exact via_prefix stable hp hq hr a b
  · rintro ⟨_, a, b⟩
    exact (ReflTransGen.single a).tail b

variable {Γ : Ctx sig} {δ : (model N).env Γ}

theorem stable {x : N} (h : supp (𝔸 := N) δ ⊆ {x}) (D : Assn (model N) Γ) :
    ∀ (π : FinPerm N), π x = x → ∀ r ∈ D.sat δ, π • r ∈ D.sat δ := by
  intro π k r hr
  have eq : π • δ = δ := smul_eq_of_fixes_supp fun a ha => by
    rw [Finset.mem_singleton.mp (h ha), k]
  rw [← eq]
  exact D.smul_mem π _ _ hr

theorem path_iff_prefix (h : supp (𝔸 := N) δ ⊆ {x}) {D : Assn (model N) Γ}
    (hp : p ∈ D.sat δ) (hq : q ∈ D.sat δ) :
    ReflTransGen (Edge (D.sat δ)) p q ↔ ∃ r ∈ D.sat δ, Below x r p ∧ Below x r q := by
  refine ⟨fun path => common_prefix hp path x, ?_⟩
  rintro ⟨r, hr, a, b⟩
  obtain ⟨_, i, j⟩ := via_prefix (stable h D) hp hq hr a b
  exact (ReflTransGen.single i).tail j

end SSA.RootedMeet.Proofs
