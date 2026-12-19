module

public import Silmaril.Proofs.SSA.WitnessViews.Residual

/-! # Necessary support and symmetry conditions on keys

Independent extension of **Neel Krishnaswami**’s *ssa-v2* base label equations.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/witness-views.md`.
-/

@[expose] public noncomputable section

namespace SSA.WitnessViews.Proofs

open Ref Nom SSA.Std SepAlg RecordBasis RecordSaturation
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A Z Y : sig.Ty}
  {γ : (model N).env Γ} {x : (model N).ty A} {w : Heap N}

theorem read_support {Q : Assn (model N) (A :: Γ)} (f : Reads Q)
    {δ : (model N).env Γ} {x : (model N).ty A} {w : Heap N} (p : w ∈ Q.sat (δ, x)) :
    supp (𝔸 := N) x ⊆ supp (δ, w) := by
  refine supp_subset fun π fix => ?_
  have e : (π • δ, π • w) = (δ, w) := smul_eq_of_fixes_supp (x := (δ, w)) fix
  have q := Q.smul_mem π (δ, x) w p
  change π • w ∈ Q.sat (π • δ, π • x) at q
  rw [(Prod.mk.inj e).1, (Prod.mk.inj e).2] at q
  exact f δ (join_comm (join_emp w)) (join_comm (join_emp w)) q p

/-- At a minimal input, the environment, heap and some witness must
supply all argument names. Failure excludes every key sort. -/
theorem view_bound {P : Assn (model N) (A :: Y :: Γ)} (c : HasView P)
    {γ : (model N).env Γ} {x : (model N).ty A} {w : Heap N}
    (h : w ∈ (basis (hidden P)).sat (γ, x)) :
    ∃ y, w ∈ P.sat ((γ, y), x) ∧ supp (𝔸 := N) x ⊆ supp ((γ, y), w) := by
  obtain ⟨_, R, f, _, a, b⟩ := c
  obtain ⟨p, v, ⟨z, hp⟩, _, j⟩ := b _ h.1
  obtain ⟨y, hy, sub⟩ := a γ z x p hp
  have ef : v = emp := by
    by_contra ne
    exact h.2 ⟨p, v, ⟨y, hy⟩, ⟨trivial, ne⟩, j⟩
  subst v
  have ep := join_cancel j (join_emp w)
  subst p
  refine ⟨y, hy, (read_support f hp).trans ?_⟩
  simp only [supp_prod] at sub ⊢
  exact Finset.union_subset_union_left (Finset.union_subset Finset.subset_union_left sub)

/-- When no cell address is in the environment, a second compatible
copy can change an argument name outside the environment. -/
theorem ambiguous_of_disjoint {Q : Assn (model N) (A :: Γ)}
    (p : w ∈ Q.sat (γ, x)) (hd : Disjoint w.dom (supp γ)) (hx : ¬ supp (𝔸 := N) x ⊆ supp γ) :
    w ∈ (ambiguous Q).sat (γ, x) := by
  -- Adapt the argument in Silmaril/Proofs/SSA/WitnessPackets/Bound.lean.
  let M := w.dom ∪ (supp x \ supp γ)
  have hM : Disjoint M (supp γ) := Finset.disjoint_union_left.mpr
    ⟨hd, Finset.disjoint_left.mpr fun _ h => (Finset.mem_sdiff.mp h).2⟩
  obtain ⟨π, fix, apart⟩ := exists_fresh_perm M (supp γ) (w.dom ∪ supp x) hM
  have moved {a} (ha : a ∈ M) : π a ∉ w.dom ∪ supp x :=
    Finset.disjoint_left.mp apart (Finset.mem_map.mpr ⟨a, ha, rfl⟩)
  have dj : Disjoint (π • w).dom w.dom := by
    rw [Heap.smul_dom]
    refine Finset.disjoint_left.mpr fun _ hb h => ?_
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hb
    exact moved (Finset.mem_union_left _ ha) (Finset.mem_union_left _ h)
  have j : Join (π • w) w ((π • w).union w) := ⟨dj, rfl⟩
  have q := Q.smul_mem π (γ, x) w p
  change π • w ∈ Q.sat (π • γ, π • x) at q
  rw [smul_eq_of_fixes_supp fix] at q
  refine ⟨p, π • x, ?_, _, q, _, _, _, j, join_comm j⟩
  intro e
  apply hx
  intro a ha
  by_contra ne
  have t : π a ∈ supp (𝔸 := N) x := by
    have h : π a ∈ supp (𝔸 := N) (π • x) := mem_supp_smul.mpr (by simpa using ha)
    rwa [e] at h
  exact moved (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨ha, ne⟩)) (Finset.mem_union_right _ t)

theorem read_disjoint {Q : Assn (model N) (A :: Γ)} (f : Reads Q)
    (p : w ∈ Q.sat (γ, x)) (hd : Disjoint w.dom (supp γ)) : supp (𝔸 := N) x ⊆ supp γ := by
  by_contra ne
  obtain ⟨_, z, d, v, h, _, _, _, j, k⟩ := ambiguous_of_disjoint p hd ne
  exact d (f γ k j h p)

/-- The key has to respect *every* witness in its orbit, even though
the definition of exposure asks for just one of them. -/
theorem key_support {R : Assn (model N) (A :: Z :: Γ)} {P : Assn (model N) (A :: Y :: Γ)}
    (g : Reads (WitnessPackets.swap R)) (e : Exposes R P) (o : OneOrbit P)
    {z : (model N).ty Z} (r : w ∈ R.sat ((γ, z), x))
    {y : (model N).ty Y} (p : w ∈ P.sat ((γ, y), x)) : supp (𝔸 := N) z ⊆ supp (γ, y) := by
  obtain ⟨v, h, s⟩ := e γ z x w r
  obtain ⟨π, b, c, d, a⟩ := o γ x w v y h p
  have u := R.smul_mem π ((γ, z), x) w r
  change π • w ∈ R.sat ((π • γ, π • z), π • x) at u
  rw [b, c, d] at u
  have j := join_comm (join_emp w)
  have same : π • z = z := g (γ, x) j j u r
  have e' : π • (γ, v) = (γ, y) := Prod.ext b a
  rw [← same, ← e']
  exact fun _ h => mem_supp_smul.mpr (s (mem_supp_smul.mp h))

private theorem symmetry_at {P : Assn (model N) (A :: Y :: Γ)}
    {R : Assn (model N) (A :: Z :: Γ)} (f : Reads R) (g : Reads (WitnessPackets.swap R))
    (e : Exposes R P) (o : OneOrbit P) {z : (model N).ty Z} (q : w ∈ R.sat ((γ, z), x))
    {y v : (model N).ty Y} (hp : w ∈ P.sat ((γ, y), x)) (hq : w ∈ P.sat ((γ, v), x))
    (hv : supp (𝔸 := N) y ∩ supp v ⊆ supp γ) (hw : Disjoint w.dom (supp γ)) :
    supp (𝔸 := N) x ⊆ supp γ := by
  have s₁ := key_support g e o q hp
  have s₂ := key_support g e o q hq
  have sz : supp (𝔸 := N) (γ, z) ⊆ supp γ := by
    simp only [supp_prod] at s₁ s₂ ⊢
    refine Finset.union_subset (Finset.Subset.refl _) ?_
    intro i hi
    rcases Finset.mem_union.mp (s₁ hi) with t | t
    · exact t
    rcases Finset.mem_union.mp (s₂ hi) with u | u
    · exact u
    exact hv (Finset.mem_inter.mpr ⟨t, u⟩)
  exact (read_disjoint f q (hw.mono_right sz)).trans sz

/-- A necessary test for reversible observation, independent of the sort of key.
The two witness supports may share names from the environment. -/
theorem symmetry_bound {P : Assn (model N) (A :: Y :: Γ)}
    (h : HasView P) (o : OneOrbit P) (a : Antichain (hidden P))
    {y v : (model N).ty Y} (hp : w ∈ P.sat ((γ, y), x)) (hq : w ∈ P.sat ((γ, v), x))
    (hv : supp (𝔸 := N) y ∩ supp v ⊆ supp γ) (hw : Disjoint w.dom (supp γ)) :
    supp (𝔸 := N) x ⊆ supp γ := by
  obtain ⟨_, R, f, g, e, b⟩ := h
  obtain ⟨p, s, ⟨z, q⟩, _, j⟩ := b (γ, x) ⟨y, hp⟩
  obtain ⟨u, hp', _⟩ := e γ z x p q
  have zero := a (γ, x) p s w ⟨u, hp'⟩ ⟨y, hp⟩ j
  subst s
  have eq := join_cancel j (join_emp w)
  subst p
  exact symmetry_at f g e o q hp hq hv hw

/-- If every minimal input fails the support or symmetry test, *every* covering
exposed graph retains the entire problem, even a nonfunctional graph. -/
theorem irreducible {P : Assn (model N) (A :: Y :: Γ)} (o : OneOrbit P)
    (m : Antichain (hidden P)) (i : (visible P).Entails .bot)
    (blocked : ∀ γ x w, w ∈ (hidden P).sat (γ, x) →
      (∀ y, w ∈ P.sat ((γ, y), x) → ¬ supp (𝔸 := N) x ⊆ supp ((γ, y), w)) ∨
      (Disjoint w.dom (supp γ) ∧ ∃ y v, w ∈ P.sat ((γ, y), x) ∧ w ∈ P.sat ((γ, v), x) ∧
        supp y ∩ supp v ⊆ supp (𝔸 := N) γ))
    {Q : Assn (model N) (A :: Z :: Γ)} (e : Exposes Q P) (c : (hidden P).Entails ((hidden Q).star .top)) :
    remainder Q = hidden P := by
  apply Assn.ext
  rintro ⟨γ, x⟩
  ext w
  constructor
  · rintro ⟨⟨z, b⟩, _⟩
    obtain ⟨y, h, _⟩ := e γ z x w b
    exact ⟨y, h⟩
  intro h
  obtain ⟨p, s, ⟨z, q⟩, _, j⟩ := c (γ, x) h
  obtain ⟨y, hp, sub⟩ := e γ z x p q
  have zero := m (γ, x) p s w ⟨y, hp⟩ h j
  subst s
  have eq := join_cancel j (join_emp w)
  subst p
  by_contra ne
  let R := diff Q (skip (remainder Q) Z)
  obtain ⟨f, g⟩ := discarded_reads Q
  have r : w ∈ R.sat ((γ, z), x) := ⟨q, ne⟩
  rcases blocked γ x w h with a | ⟨dis, u, v, b, t, hv⟩
  · apply a y hp
    refine (read_support f r).trans ?_
    simp only [supp_prod] at sub ⊢
    exact Finset.union_subset_union_left (Finset.union_subset Finset.subset_union_left sub)
  · have expose : Exposes R P := fun γ z x w h => e γ z x w h.1
    have hx := symmetry_at f g expose o r b t hv dis
    have sx : supp (𝔸 := N) x ⊆ supp (γ, u) := by
      rw [supp_prod]
      exact hx.trans Finset.subset_union_left
    exact i ((γ, u), x) ⟨b, sx⟩

end SSA.WitnessViews.Proofs
