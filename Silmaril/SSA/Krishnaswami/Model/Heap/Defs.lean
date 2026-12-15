module

public import Silmaril.SSA.Krishnaswami.Run.Defs.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Model/Heap.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# A model: heaps (lab-assertions-par.md 10.7)

Finite maps from names to values, where a value is a number or a name.  They are a nominal
separation algebra with (W1).

* `Val 𝔸`: a number or a name.
* `Heap 𝔸`: a finite set of names and a value at each.
* The join of two heaps with disjoint domains is their union.
* `Heap.supp_eq`: the support of a heap is its domain and the names that it stores.
* `Heap.w1`: (W1).
-/

@[expose] public section

namespace SSA

open Nom SepAlg

/-- A value: a number or a name. -/
inductive Val (𝔸 : Type) where
  | num (n : ℕ)
  | name (a : 𝔸)
  deriving DecidableEq

namespace Val

variable {𝔸 : Type}

instance : SMul (FinPerm 𝔸) (Val 𝔸) where
  smul π v := match v with
    | num n => num n
    | name a => name (π a)

@[simp] theorem smul_num (π : FinPerm 𝔸) (n : ℕ) : π • (num n : Val 𝔸) = num n := rfl

@[simp] theorem smul_name (π : FinPerm 𝔸) (a : 𝔸) : π • name a = name (π a) := rfl

/-- The names of a value. -/
def names : Val 𝔸 → Finset 𝔸
  | num _ => ∅
  | name a => {a}

@[simp] theorem names_num (n : ℕ) : (num n : Val 𝔸).names = ∅ := rfl

@[simp] theorem names_name (a : 𝔸) : (name a).names = {a} := rfl

theorem smul_eq_self {π : FinPerm 𝔸} {v : Val 𝔸} (h : ∀ a ∈ v.names, π a = a) : π • v = v := by
  cases v with
  | num n => rfl
  | name a => rw [smul_name, h a (Finset.mem_singleton_self a)]

instance : Nominal 𝔸 (Val 𝔸) where
  one_smul v := by cases v <;> rfl
  mul_smul π σ v := by cases v <;> rfl
  exists_supports v := ⟨v.names, fun _ hπ => smul_eq_self fun a ha => hπ a (Finset.mem_coe.2 ha)⟩

end Val

/-- A heap: finitely many names, and a value at each. -/
structure Heap (𝔸 : Type) where
  dom : Finset 𝔸
  val : 𝔸 → Option (Val 𝔸)
  hdom : ∀ a, a ∈ dom ↔ val a ≠ none

namespace Heap

variable {𝔸 : Type}

instance : SMul (FinPerm 𝔸) (Heap 𝔸) where
  smul π h := ⟨h.dom.map π.toEmbedding, fun a => (h.val (π⁻¹ a)).map fun v => π • v, fun a => by
    rw [FinPerm.mem_map, h.hdom, ne_eq, ne_eq, Option.map_eq_none_iff]⟩

@[simp] theorem smul_val (π : FinPerm 𝔸) (h : Heap 𝔸) (a : 𝔸) :
    (π • h).val a = (h.val (π⁻¹ a)).map fun v => π • v :=
  rfl

@[simp] theorem smul_dom (π : FinPerm 𝔸) (h : Heap 𝔸) : (π • h).dom = h.dom.map π.toEmbedding :=
  rfl

/-- The heap with no name. -/
def empty : Heap 𝔸 := ⟨∅, fun _ => none, fun a => by simp⟩

variable [DecidableEq 𝔸]

/-- The names that a heap stores. -/
def rng (h : Heap 𝔸) : Finset 𝔸 := h.dom.biUnion fun a => (h.val a).elim ∅ Val.names

/-- The union of two heaps; the first has the say where both are defined. -/
def union (h g : Heap 𝔸) : Heap 𝔸 :=
  ⟨h.dom ∪ g.dom, fun a => (h.val a).or (g.val a), fun a => by
    rw [Finset.mem_union, h.hdom, g.hdom]
    cases h.val a <;> simp⟩

/-- `w` is the union of `h` and `g`, whose domains are disjoint. -/
def IsJoin (h g w : Heap 𝔸) : Prop := Disjoint h.dom g.dom ∧ w = union h g

end Heap

end SSA
