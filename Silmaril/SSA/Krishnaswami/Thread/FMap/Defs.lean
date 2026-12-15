module

public import Silmaril.SSA.Krishnaswami.Run.Defs.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/FMap.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Finite maps from names to cells

Finite maps from names to the elements of a type `β`.  The elements of `β` are cells: they have
a partial join and no unit.  The maps are a nominal separation algebra with (W1).  This is the
general form of `SSA/Model/Heap.lean`, where a cell cannot be shared.

* `Cell β`: a partial join on `β` with no unit.  It is commutative, associative, functional and
  cancellative, and no cell is absorbed.
* `NomCell 𝔸 β`: `β` is a nominal set, the join is equivariant, and the support of a join is
  the union of the supports.
* `Excl β`: the cells that cannot be shared.  No two of them have a join.
* `FMap 𝔸 β`: a finite set of names and a cell at each.
* `FMap.empty`, `FMap.single`, `FMap.insert`, `FMap.erase`: the operations on maps.
* `OJoin`: the join of two optional cells.  `none` is its unit.
* `FMap.IsJoin`: the join of two maps, name by name.
* The instance `NomSepAlg 𝔸 (FMap 𝔸 β)`, with `FMap.join_iff`.
* `FMap.supp_eq`, `FMap.mem_supp`: the support of a map is its domain and the names of its cells.
* `FMap.w1`: (W1).
* `FMap.join_dom`, `FMap.join_val_left_none`, `FMap.join_val_right_none`, `FMap.join_val_some`,
  `FMap.join_single_of_not_mem`, `FMap.join_erase_single`: facts about the join.
* `FMap.join_excl_disjoint`: maps of cells that cannot be shared have a join only if their
  domains are disjoint.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

/-! ## Cells -/

/-- A type of cells: a partial join `cjoin a b c`, "`c` is `a · b`", with no unit. -/
class Cell (β : Type*) where
  /-- `c` is `a · b` -/
  cjoin : β → β → β → Prop
  cjoin_comm {a b c : β} : cjoin a b c → cjoin b a c
  cjoin_assoc {a b c ab abc : β} :
    cjoin a b ab → cjoin ab c abc → ∃ bc, cjoin b c bc ∧ cjoin a bc abc
  /-- `·` is a partial function -/
  cjoin_func {a b c c' : β} : cjoin a b c → cjoin a b c' → c = c'
  /-- `·` is cancellative -/
  cjoin_cancel {a a' g c : β} : cjoin a g c → cjoin a' g c → a = a'
  /-- no cell is absorbed -/
  cjoin_irrefl {a g : β} : ¬ cjoin a g g

/-- A nominal type of cells: the cells are a nominal set, the join is equivariant, and the
support of a join is the union of the supports. -/
class NomCell (𝔸 : Type*) (β : Type*) [DecidableEq 𝔸] [Infinite 𝔸] extends
    Nominal 𝔸 β, Cell β where
  cjoin_smul (π : FinPerm 𝔸) {a b c : β} : cjoin a b c → cjoin (π • a) (π • b) (π • c)
  cjoin_supp {a b c : β} : cjoin a b c → supp (𝔸 := 𝔸) c = supp a ∪ supp b

/-! ## Cells that cannot be shared -/

/-- A cell that cannot be shared: no two of them have a join. -/
structure Excl (β : Type*) where
  /-- the content of the cell -/
  val : β

namespace Excl

variable {𝔸 : Type*} {β : Type*}

instance instCell : Cell (Excl β) where
  cjoin _ _ _ := False
  cjoin_comm := False.elim
  cjoin_assoc h _ := False.elim h
  cjoin_func h _ := False.elim h
  cjoin_cancel h _ := False.elim h
  cjoin_irrefl := id

/-- Two cells that cannot be shared have no join. -/
theorem not_cjoin {a b c : Excl β} : ¬ Cell.cjoin a b c := id

instance instSMul [SMul (FinPerm 𝔸) β] : SMul (FinPerm 𝔸) (Excl β) where
  smul π x := ⟨π • x.val⟩

@[simp] theorem smul_mk [SMul (FinPerm 𝔸) β] (π : FinPerm 𝔸) (b : β) :
    π • Excl.mk b = Excl.mk (π • b) :=
  rfl

@[simp] theorem smul_val [SMul (FinPerm 𝔸) β] (π : FinPerm 𝔸) (x : Excl β) :
    (π • x).val = π • x.val :=
  rfl

instance instNominal [Nominal 𝔸 β] : Nominal 𝔸 (Excl β) where
  one_smul x := congrArg Excl.mk (one_smul _ x.val)
  mul_smul π σ x := congrArg Excl.mk (mul_smul π σ x.val)
  exists_supports x := by
    obtain ⟨s, hs⟩ := Nominal.exists_supports (𝔸 := 𝔸) x.val
    exact ⟨s, fun π hπ => congrArg Excl.mk (hs π hπ)⟩

variable [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 β]

/-- The names of a cell that cannot be shared are the names of its content. -/
theorem supp_mk (b : β) : supp (𝔸 := 𝔸) (Excl.mk b) = supp b :=
  Finset.Subset.antisymm (supp_map_subset Excl.mk (fun _ _ => rfl) b)
    (supp_map_subset Excl.val (fun _ _ => rfl) (Excl.mk b))

theorem supp_eq (x : Excl β) : supp (𝔸 := 𝔸) x = supp x.val :=
  supp_mk x.val

instance instNomCell : NomCell 𝔸 (Excl β) where
  toNominal := inferInstance
  toCell := inferInstance
  cjoin_smul _ _ _ _ h := False.elim h
  cjoin_supp h := False.elim h

end Excl

/-! ## The join of two optional cells -/

section OJoin

variable {β : Type*} [Cell β]

/-- The join of two optional cells.  `none` is the unit, and two cells join as cells. -/
def OJoin : Option β → Option β → Option β → Prop
  | none, y, z => z = y
  | some a, none, z => z = some a
  | some a, some b, some c => Cell.cjoin a b c
  | some _, some _, none => False

namespace OJoin

theorem none_left (x : Option β) : OJoin none x x := rfl

theorem none_right (x : Option β) : OJoin x none x := by
  cases x <;> rfl

theorem none_left_iff {y z : Option β} : OJoin none y z ↔ z = y := Iff.rfl

theorem none_right_iff {x z : Option β} : OJoin x none z ↔ z = x := by
  cases x <;> exact Iff.rfl

theorem some_iff {a b c : β} : OJoin (some a) (some b) (some c) ↔ Cell.cjoin a b c := Iff.rfl

theorem not_some_some_none {a b : β} : ¬ OJoin (some a) (some b) none := id

theorem some_some_iff {a b : β} {z : Option β} :
    OJoin (some a) (some b) z ↔ ∃ c, Cell.cjoin a b c ∧ z = some c := by
  cases z with
  | none => exact ⟨False.elim, fun ⟨_, _, e⟩ => nomatch e⟩
  | some c => exact ⟨fun h => ⟨c, h, rfl⟩, fun ⟨_, h, e⟩ => Option.some.inj e ▸ h⟩

end OJoin

end OJoin

/-! ## Finite maps -/

/-- A finite map: finitely many names, and a cell at each. -/
structure FMap (𝔸 : Type*) (β : Type*) where
  /-- the names that have a cell -/
  dom : Finset 𝔸
  /-- the cell at a name -/
  val : 𝔸 → Option β
  hdom : ∀ a, a ∈ dom ↔ val a ≠ none

namespace FMap

variable {𝔸 : Type*} {β : Type*}

/-- The map with no name. -/
def empty : FMap 𝔸 β := ⟨∅, fun _ => none, fun a => by simp⟩

/-! ### The action of the permutations -/

section SMul

variable [SMul (FinPerm 𝔸) β]

instance instSMul : SMul (FinPerm 𝔸) (FMap 𝔸 β) where
  smul π m := ⟨m.dom.map π.toEmbedding, fun a => (m.val (π⁻¹ a)).map fun b => π • b, fun a => by
    rw [FinPerm.mem_map, m.hdom, ne_eq, ne_eq, Option.map_eq_none_iff]⟩

end SMul

/-! ### The join -/

/-- `m` is the join of `m₁` and `m₂`, name by name. -/
def IsJoin [Cell β] (m₁ m₂ m : FMap 𝔸 β) : Prop :=
  ∀ a, OJoin (m₁.val a) (m₂.val a) (m.val a)

end FMap

end SSA
