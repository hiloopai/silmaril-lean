module

public import Silmaril.SSA.HeapSlice.ValueHeap.Defs
import Silmaril.Proofs.SSA.HeapSlice.ValueHeap

/-! # The nominal separation algebra of finite partial maps (§1.2) -/

@[expose] public section

namespace Silmaril.SSA.HeapSlice.ValueHeap

open _root_.SSA _root_.SSA.Nom

variable {A V : Type} [DecidableEq A] {h g : ValueHeap A V}

theorem mem_names (s : V → Finset A) (a : A) :
    a ∈ h.names s ↔ a ∈ h.dom ∨ ∃ b v, h.val b = some v ∧ a ∈ s v :=
  Proofs.mem_names s a

theorem union_comm (hd : Disjoint h.dom g.dom) : union h g = union g h :=
  Proofs.union_comm hd

theorem union_assoc (h g k : ValueHeap A V) : union (union h g) k = union h (union g k) :=
  ext fun _ => Option.or_assoc

theorem compatible_left (h g k : ValueHeap A V) :
    (Disjoint h.dom g.dom ∧ Disjoint (union h g).dom k.dom) ↔
      Disjoint h.dom g.dom ∧ Disjoint h.dom k.dom ∧ Disjoint g.dom k.dom := by
  rw [union_dom, Finset.disjoint_union_left]

theorem compatible_right (h g k : ValueHeap A V) :
    (Disjoint g.dom k.dom ∧ Disjoint h.dom (union g k).dom) ↔
      Disjoint h.dom g.dom ∧ Disjoint h.dom k.dom ∧ Disjoint g.dom k.dom := by
  rw [union_dom, Finset.disjoint_union_right, and_comm, and_assoc]

instance : SepAlg (ValueHeap A V) where
  Join := IsJoin
  emp := empty
  join_comm := fun ⟨hd, e⟩ => ⟨hd.symm, e.trans (union_comm hd)⟩
  join_assoc := by
    rintro h g k _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    obtain ⟨c, d⟩ := (compatible_right ..).mpr ((compatible_left h g k).mp ⟨a, b⟩)
    exact ⟨union g k, ⟨c, rfl⟩, d, union_assoc h g k⟩
  join_emp h := ⟨Finset.disjoint_empty_right _, ext fun a => by simp [empty]⟩
  join_func := fun j k => j.2.trans k.2.symm
  join_cancel := by exact Proofs.cancel

theorem join_iff {w : ValueHeap A V} :
    SepAlg.Join h g w ↔ Disjoint h.dom g.dom ∧ w = union h g := Iff.rfl

variable [Nominal A V]

theorem smul_single (π : FinPerm A) (a : A) (v : V) :
    π • single a v = single (π a) (π • v) :=
  Proofs.smul_single π a v

theorem smul_union (π : FinPerm A) (h g : ValueHeap A V) :
    π • union h g = union (π • h) (π • g) :=
  ext fun _ => Option.map_or

/-- Any choice of finite supports for the values gives a support for the heap. -/
theorem supports_names (s : V → Finset A) (hs : ∀ v, Supports (s v : Set A) v) :
    Supports (h.names s : Set A) h :=
  Proofs.supports_names s hs

instance : Nominal A (ValueHeap A V) where
  exists_supports h := by
    choose s hs using (Nominal.exists_supports (𝔸 := A) (X := V))
    exact ⟨h.names s, supports_names s hs⟩

instance : NomSepAlg A (ValueHeap A V) where
  join_smul π := by
    rintro h g _ ⟨d, rfl⟩
    exact ⟨by simpa only [smul_dom, Finset.disjoint_map] using d, smul_union π h g⟩

end Silmaril.SSA.HeapSlice.ValueHeap
