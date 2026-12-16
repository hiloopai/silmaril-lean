module

public import Silmaril.SSA.LawsAudit.Cell.Defs

/-!
# Fresh keys in the standard heap

New proofs for Neel Krishnaswami's *ssa-v2*, `notes/concurrent/syntax.md`
§§1.3 and 3.8. The two-step representation in `equations.md` §4.8 uses `new`.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.LawsAudit.Cell.Proofs

open Nom SepAlg Ref SSA.Std

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

private theorem sat (v : Val 𝔸) (a : 𝔸) :
    (atResult v).sat a = {Heap.single a v} := by
  unfold atResult
  ext p
  change p ∈ (pt (.var .z) (.var (.s .z)) : Assn (model 𝔸) [.base .loc, .base .val]).sat
    ((PUnit.unit, v), a) ↔ p = Heap.single a v
  rw [mem_pt, Std.val_var_s, Std.val_var_z, Std.val_var_z]

private theorem family_support (v : Val 𝔸) : supp (𝔸 := 𝔸) (atResult v) = supp v := by
  apply Finset.Subset.antisymm
  · have h := (pt (𝔸 := 𝔸) (Γ := [.base .loc, .base .val]) (.var .z) (.var (.s .z))).supp_fam
      (PUnit.unit, v)
    change supp (𝔸 := 𝔸) (atResult v) ⊆ supp (PUnit.unit, v) at h
    rwa [supp_prod, supp_punit, Finset.empty_union] at h
  · apply supp_subset
    intro π hπ
    let a := Classical.choice (inferInstance : Nonempty 𝔸)
    have h := Fam.smul_mem (𝓟 := atResult v) hπ (a := a) (p := Heap.single a v) (by rw [sat]; rfl)
    rw [sat, Heap.smul_single] at h
    exact (single_inj h).2

private theorem bound (v : Val 𝔸) (a : 𝔸) :
    supp (𝔸 := 𝔸) (a, Heap.single a v) \ supp (atResult v) = {a} \ supp v := by
  rw [family_support, supp_prod, supp_name, Heap.supp_single]
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
  tauto

/-- Exactly the allocations and the public names carried by the contents
that are free as keys. The latter results have no bound name. -/
theorem outcomes (v : Val 𝔸) (w : Heap 𝔸) (o : Res 𝔸 (𝔸 × Heap 𝔸)) :
    o ∈ inhaleSet (atResult v) w ↔
      (∃ a, a ∉ supp w ∧ a ∉ supp v ∧ o = Res.mk {a} (a, w.set a v)) ∨
      (∃ a ∈ supp v, a ∉ w.dom ∧ o = Res.mk ∅ (a, w.set a v)) := by
  have used : ∀ a ∈ supp (𝔸 := 𝔸) v, {a} \ supp v = ∅ := fun a ha =>
    Finset.sdiff_eq_empty_iff_subset.mpr (Finset.singleton_subset_iff.mpr ha)
  have fresh : ∀ a ∉ supp (𝔸 := 𝔸) v, {a} \ supp v = {a} := by
    intro a ha
    ext b
    simp only [Finset.mem_sdiff, Finset.mem_singleton]
    exact ⟨And.left, fun h => ⟨h, h ▸ ha⟩⟩
  constructor
  · rintro ⟨a, p, z, hp, hj, hd, e⟩
    rw [sat, Set.mem_singleton_iff] at hp
    subst p
    obtain ⟨_, hkey, rfl, _⟩ := of_join_single hj
    rw [bound] at hd e
    by_cases hv : a ∈ supp (𝔸 := 𝔸) v
    · rw [used a hv] at e
      exact .inr ⟨a, hv, hkey, e⟩
    · rw [fresh a hv] at hd e
      exact .inl ⟨a, Finset.disjoint_singleton_left.mp hd, hv, e⟩
  · rintro (⟨a, hw, hv, rfl⟩ | ⟨a, hv, hw, rfl⟩)
    · refine ⟨a, Heap.single a v, w.set a v, by rw [sat]; rfl,
        Heap.join_single (fun h => hw (Heap.dom_subset_supp w h)) v, ?_, ?_⟩
      · rw [bound, fresh a hv]
        exact Finset.disjoint_singleton_left.mpr hw
      · rw [bound, fresh a hv]
    · refine ⟨a, Heap.single a v, w.set a v, by rw [sat]; rfl, Heap.join_single hw v, ?_, ?_⟩
      · rw [bound, used a hv]
        exact Finset.disjoint_empty_left _
      · rw [bound, used a hv]

/-- Exact equality of the nominal step sets at a standard heap. Numeric
contents always pass. A stored name must already be an allocated key. -/
theorem alloc_iff (v : Val 𝔸) (w : Heap 𝔸) :
    (mach 𝔸).step ⟨SEOp.alloc, v⟩ w = some (inhaleSet (atResult v) w) ↔ supp v ⊆ w.dom := by
  rw [Std.step_alloc]
  change some (_ : Set (Res 𝔸 (𝔸 × Heap 𝔸))) = some (inhaleSet (atResult v) w) ↔ _
  rw [Option.some.injEq]
  constructor
  · intro h a ha
    by_contra hw
    have bad := (outcomes v w _).mpr (.inr ⟨a, ha, hw, rfl⟩)
    rw [← h] at bad
    obtain ⟨b, _, hb, eq⟩ := bad
    have k : b = a := congrArg Prod.fst (Res.eq_of_mk_eq_mk_empty eq.symm).1
    exact hb (k.symm ▸ ha)
  · intro h
    ext o
    rw [outcomes]
    exact ⟨Or.inl, fun k => k.elim id fun ⟨a, ha, hw, _⟩ => False.elim (hw (h ha))⟩

/-- On finite heaps, strict exactness of an extension-closed assertion
forces emptiness. Testing whether each key is owned already suffices. -/
theorem exact_upward_empty (P : Set (Heap 𝔸)) (up : star P Set.univ ⊆ P)
    (test : ∀ a : 𝔸, (∀ h ∈ P, a ∈ h.dom) ∨ (∀ h ∈ P, a ∉ h.dom)) : P = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro h hx
  obtain ⟨a, ha⟩ := h.dom.exists_notMem
  have k := Heap.join_single ha (.num 0)
  have y := up ⟨h, _, hx, Set.mem_univ _, k⟩
  exact (test a).elim (fun t => ha (t h hx)) (fun t => t _ y (by simp))

end SSA.LawsAudit.Cell.Proofs
