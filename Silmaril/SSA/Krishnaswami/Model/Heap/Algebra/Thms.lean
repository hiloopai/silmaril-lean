module

public import Silmaril.SSA.Krishnaswami.Model.Heap.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Model.Heap.Algebra

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Model/Heap.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA

open Nom SepAlg

namespace Val

variable {𝔸 : Type}

variable [DecidableEq 𝔸] [Infinite 𝔸]

/-- The support of a value is its names. -/
theorem supp_eq (v : Val 𝔸) : supp (𝔸 := 𝔸) v = v.names :=
  proof_supp_eq v

theorem supp_num (n : ℕ) : supp (𝔸 := 𝔸) (num n : Val 𝔸) = ∅ := supp_eq _

theorem supp_name (a : 𝔸) : supp (𝔸 := 𝔸) (name a) = {a} := supp_eq _

end Val

namespace Heap

variable {𝔸 : Type}

theorem ext_val {h h' : Heap 𝔸} (e : h.val = h'.val) : h = h' :=
  proof_ext_val e

theorem val_eq_none {h : Heap 𝔸} {a : 𝔸} (ha : a ∉ h.dom) : h.val a = none :=
  proof_val_eq_none ha

theorem mem_dom_of_eq_some {h : Heap 𝔸} {a : 𝔸} {v : Val 𝔸} (e : h.val a = some v) :
    a ∈ h.dom :=
  proof_mem_dom_of_eq_some e

variable [DecidableEq 𝔸]

theorem mem_rng {h : Heap 𝔸} {b : 𝔸} : b ∈ h.rng ↔ ∃ a, h.val a = some (Val.name b) :=
  proof_mem_rng

theorem names_subset_rng {h : Heap 𝔸} {a : 𝔸} {v : Val 𝔸} (e : h.val a = some v) :
    v.names ⊆ h.rng :=
  proof_names_subset_rng e

/-- A permutation that fixes the domain and the names stored fixes the heap. -/
theorem smul_eq_self {π : FinPerm 𝔸} {h : Heap 𝔸} (hπ : ∀ a ∈ h.dom ∪ h.rng, π a = a) :
    π • h = h :=
  proof_smul_eq_self hπ

instance : Nominal 𝔸 (Heap 𝔸) where
  one_smul := by exact proof_one_smul
  mul_smul := by exact proof_mul_smul
  exists_supports h := ⟨h.dom ∪ h.rng, fun _ hπ => smul_eq_self fun a ha => hπ a (Finset.mem_coe.2 ha)⟩

theorem union_comm {h g : Heap 𝔸} (hd : Disjoint h.dom g.dom) : union h g = union g h :=
  proof_union_comm hd

theorem union_assoc (a b c : Heap 𝔸) : union (union a b) c = union a (union b c) :=
  proof_union_assoc a b c

theorem smul_union (π : FinPerm 𝔸) (h g : Heap 𝔸) : π • union h g = union (π • h) (π • g) :=
  proof_smul_union π h g

instance : NomSepAlg 𝔸 (Heap 𝔸) where
  Join := IsJoin
  emp := empty
  join_comm := fun ⟨hd, e⟩ => ⟨hd.symm, e.trans (union_comm hd)⟩
  join_assoc := by exact proof_join_assoc
  join_emp h := ⟨Finset.disjoint_empty_right _, ext_val (funext fun a => by
    show h.val a = (h.val a).or none
    cases h.val a <;> rfl)⟩
  join_func := fun ⟨_, e⟩ ⟨_, e'⟩ => e.trans e'.symm
  join_cancel := by exact proof_join_cancel
  join_smul := by exact proof_join_smul

theorem join_iff {h g w : Heap 𝔸} : Join h g w ↔ Disjoint h.dom g.dom ∧ w = union h g := Iff.rfl

theorem rng_union {h g : Heap 𝔸} (hd : Disjoint h.dom g.dom) :
    (union h g).rng = h.rng ∪ g.rng :=
  proof_rng_union hd

end Heap

end SSA
