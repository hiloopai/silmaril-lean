module

public import Silmaril.SSA.Krishnaswami.Thread.FMap.Part1.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Thread.FMap.Part2

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/FMap.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA

open Nom SepAlg

namespace FMap

variable {𝔸 : Type*} {β : Type*}

section Ops

variable [DecidableEq 𝔸]

variable [SMul (FinPerm 𝔸) β]

theorem smul_single (π : FinPerm 𝔸) (a : 𝔸) (b : β) :
    π • single a b = single (π a) (π • b) :=
  proof_smul_single π a b

theorem smul_insert (π : FinPerm 𝔸) (m : FMap 𝔸 β) (a : 𝔸) (b : β) :
    π • m.insert a b = (π • m).insert (π a) (π • b) :=
  proof_smul_insert π m a b

theorem smul_erase (π : FinPerm 𝔸) (m : FMap 𝔸 β) (a : 𝔸) :
    π • m.erase a = (π • m).erase (π a) :=
  proof_smul_erase π m a

end Ops

/-! ### The support -/

section Supp

variable [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 β]

/-- The names of the domain of a map are names of the map. -/
theorem dom_subset_supp (m : FMap 𝔸 β) : m.dom ⊆ supp (𝔸 := 𝔸) m :=
  proof_dom_subset_supp m

/-- The names of a cell in a map are names of the map. -/
theorem supp_val_subset {m : FMap 𝔸 β} {a : 𝔸} {b : β} (e : m.val a = some b) :
    supp (𝔸 := 𝔸) b ⊆ supp m :=
  proof_supp_val_subset e

/-- The support of a map is its domain and the names of its cells. -/
theorem supp_eq (m : FMap 𝔸 β) :
    supp (𝔸 := 𝔸) m = m.dom ∪ m.dom.biUnion fun a => (m.val a).elim ∅ (supp (𝔸 := 𝔸)) :=
  proof_supp_eq m

/-- A name of a map is in its domain or is a name of one of its cells. -/
theorem mem_supp {m : FMap 𝔸 β} {x : 𝔸} :
    x ∈ supp (𝔸 := 𝔸) m ↔ x ∈ m.dom ∨ ∃ a b, m.val a = some b ∧ x ∈ supp (𝔸 := 𝔸) b :=
  proof_mem_supp

theorem supp_empty : supp (𝔸 := 𝔸) (empty : FMap 𝔸 β) = ∅ := by
  ext x
  rw [mem_supp]
  simp

end Supp

section Join

variable [DecidableEq 𝔸] [Infinite 𝔸] [NomCell 𝔸 β]

theorem join_iff {m₁ m₂ m : FMap 𝔸 β} :
    Join m₁ m₂ m ↔ ∀ a, OJoin (m₁.val a) (m₂.val a) (m.val a) :=
  proof_join_iff

theorem emp_eq : (emp : FMap 𝔸 β) = empty := rfl

variable {m₁ m₂ m : FMap 𝔸 β} {a : 𝔸}

/-- The domain of a join is the union of the domains. -/
theorem join_dom (h : Join m₁ m₂ m) : m.dom = m₁.dom ∪ m₂.dom :=
  proof_join_dom h

theorem join_val_left_none (h : Join m₁ m₂ m) (e : m₁.val a = none) : m.val a = m₂.val a :=
  proof_join_val_left_none h e

theorem join_val_right_none (h : Join m₁ m₂ m) (e : m₂.val a = none) : m.val a = m₁.val a :=
  proof_join_val_right_none h e

/-- Where both maps have a cell, the join has the join of the cells. -/
theorem join_val_some {x y : β} (h : Join m₁ m₂ m) (e₁ : m₁.val a = some x)
    (e₂ : m₂.val a = some y) : ∃ z, Cell.cjoin x y z ∧ m.val a = some z :=
  proof_join_val_some h e₁ e₂

/-- (W1) for finite maps. -/
theorem w1 : NomSepAlg.W1 𝔸 (FMap 𝔸 β) :=
  proof_w1

end Join

/-- Maps of cells that cannot be shared have a join only if their domains are disjoint. -/
theorem join_excl_disjoint [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 β]
    {m₁ m₂ m : FMap 𝔸 (Excl β)} (h : Join m₁ m₂ m) : Disjoint m₁.dom m₂.dom :=
  proof_join_excl_disjoint h

section Join

variable [DecidableEq 𝔸] [Infinite 𝔸] [NomCell 𝔸 β]

variable {m₁ m₂ m : FMap 𝔸 β} {a : 𝔸}

/-- A map joins with a cell at a name that it does not have. -/
theorem join_single_of_not_mem {b : β} (ha : a ∉ m.dom) :
    Join m (single a b) (m.insert a b) :=
  proof_join_single_of_not_mem ha

/-- A map is the join of one of its cells and the rest. -/
theorem join_erase_single {b : β} (e : m.val a = some b) :
    Join (m.erase a) (single a b) m :=
  proof_join_erase_single e

end Join

end FMap

end SSA
