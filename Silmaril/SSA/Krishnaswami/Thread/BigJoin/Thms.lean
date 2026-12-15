module

public import Silmaril.SSA.Krishnaswami.Thread.BigJoin.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Thread.BigJoin

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/BigJoin.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA

open Nom SepAlg

section Alg

variable {L : Type*} [SepAlg L] {ι : Type*} [DecidableEq ι]

namespace BigJoin

variable {f f' : ι → L} {s t : Finset ι} {i : ι} {r x y z : L}

/-- The product depends only on the parts in `s`. -/
theorem congr (h : ∀ i ∈ s, f i = f' i) (hx : BigJoin f s x) : BigJoin f' s x :=
  proof_congr h hx

/-- The product over the empty set is the unit. -/
theorem empty_iff : BigJoin f ∅ x ↔ x = emp :=
  proof_empty_iff

/-- A part in `s` can be taken out of the product. -/
theorem take (hx : BigJoin f s x) (hi : i ∈ s) :
    ∃ r, BigJoin f (s.erase i) r ∧ Join (f i) r x :=
  proof_take hx hi

/-- The converse of `take`. -/
theorem of_take (hi : i ∈ s) (hr : BigJoin f (s.erase i) r) (hj : Join (f i) r x) :
    BigJoin f s x := by
  rw [← Finset.insert_erase hi]
  exact insert (Finset.notMem_erase i s) hr hj

/-- The product is unique. -/
theorem func (hx : BigJoin f s x) (hy : BigJoin f s y) : x = y :=
  proof_func hx hy

/-- A new part at a new index. -/
theorem put (hi : i ∉ s) (hr : BigJoin f s r) (hj : Join y r x) :
    BigJoin (Function.update f i y) (Insert.insert i s) x :=
  proof_put hi hr hj

/-- A new part at an index of `s`. -/
theorem replace (hi : i ∈ s) (hr : BigJoin f (s.erase i) r) (hj : Join y r x) :
    BigJoin (Function.update f i y) s x := by
  have h := put (Finset.notMem_erase i s) hr hj
  rwa [Finset.insert_erase hi] at h

/-- A change at `i` does not change the product over `s.erase i`. -/
theorem update_erase (hr : BigJoin f (s.erase i) r) :
    BigJoin (Function.update f i y) (s.erase i) r :=
  hr.congr fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- The product over `{i}` is `f i`. -/
theorem singleton (f : ι → L) (i : ι) : BigJoin f {i} (f i) := by
  have h : BigJoin f (Insert.insert i ∅) (f i) := insert (Finset.notMem_empty i) empty (join_emp _)
  rwa [Finset.insert_empty] at h

theorem singleton_iff : BigJoin f {i} x ↔ x = f i :=
  ⟨fun h => h.func (singleton f i), fun h => h ▸ singleton f i⟩

/-- A map that keeps the unit and the join keeps the product. -/
theorem map {L' : Type*} [SepAlg L'] (φ : L → L') (h0 : φ emp = emp)
    (hφ : ∀ a b c, Join a b c → Join (φ a) (φ b) (φ c)) (hx : BigJoin f s x) :
    BigJoin (fun i => φ (f i)) s (φ x) := by
  induction hx with
  | empty => rw [h0]; exact empty
  | insert hi _ hj ih => exact insert hi ih (hφ _ _ _ hj)

/-- The product over a disjoint union is the join of the two products. -/
theorem union (hd : Disjoint s t) (hx : BigJoin f s x) (hy : BigJoin f t y) (hz : Join x y z) :
    BigJoin f (s ∪ t) z :=
  proof_union hd hx hy hz

/-- The product over a disjoint union splits in two. -/
theorem split (hd : Disjoint s t) (hz : BigJoin f (s ∪ t) z) :
    ∃ x y, BigJoin f s x ∧ BigJoin f t y ∧ Join x y z :=
  proof_split hd hz

/-- The product does not change along an injection of the indices. -/
theorem image {κ : Type*} [DecidableEq κ] (e : ι → κ) (he : Set.InjOn e ↑s) (g : κ → L)
    (h : ∀ i ∈ s, g (e i) = f i) (hx : BigJoin f s x) : BigJoin g (s.image e) x :=
  proof_image e he g h hx

end BigJoin

end Alg

section Names

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {L : Type*} [NomSepAlg 𝔸 L]

/-- The unit has no names. -/
theorem supp_emp : supp (𝔸 := 𝔸) (emp : L) = ∅ :=
  proof_supp_emp

namespace BigJoin

variable {ι : Type*} [DecidableEq ι] {f : ι → L} {s : Finset ι} {i : ι} {x : L} {D : Finset 𝔸}

/-- With (W1), the names of a part are names of the product. -/
theorem supp_le (hW1 : NomSepAlg.W1 𝔸 L) (hx : BigJoin f s x) (hi : i ∈ s) :
    supp (𝔸 := 𝔸) (f i) ⊆ supp x :=
  proof_supp_le hW1 hx hi

/-- With (W1), the names of the product are names of the parts. -/
theorem supp_subset (hW1 : NomSepAlg.W1 𝔸 L) (hx : BigJoin f s x)
    (h : ∀ i ∈ s, supp (𝔸 := 𝔸) (f i) ⊆ D) : supp x ⊆ D :=
  proof_supp_subset hW1 hx h

end BigJoin

end Names

end SSA
