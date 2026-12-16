module

public import Silmaril.SSA.HeapSlice.Defs

/-!
# Heaps with arbitrary nominal values

Neel Krishnaswami, *A commutative state monad over heaps*, §1.2.
Generalize his `SSA.Heap` representation without changing the pinned
port. See `NOTICES/KrishnaswamiSSA` for the attribution and revision.
-/

@[expose] public section

namespace Silmaril.SSA.HeapSlice

open _root_.SSA _root_.SSA.Nom

/-- A finite partial map, with an exact finite domain. -/
structure ValueHeap (A V : Type) where
  dom : Finset A
  val : A → Option V
  hdom : ∀ a, a ∈ dom ↔ val a ≠ none

namespace ValueHeap

variable {A V : Type}

/-- Specializing to numbers and names recovers the original heap, field for field. -/
def pinned (A : Type) : ValueHeap A (Val A) ≃ Heap A where
  toFun h := ⟨h.dom, h.val, h.hdom⟩
  invFun h := ⟨h.dom, h.val, h.hdom⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[ext] theorem ext {h g : ValueHeap A V} (e : ∀ a, h.val a = g.val a) : h = g := by
  have d : h.dom = g.dom := Finset.ext fun a => by rw [h.hdom, g.hdom, e]
  cases h; cases g; cases funext e; cases d; rfl

theorem absent {h : ValueHeap A V} {a : A} (k : a ∉ h.dom) : h.val a = none :=
  Classical.byContradiction (fun h' => k ((h.hdom a).mpr h'))

theorem present {h : ValueHeap A V} {a : A} {v : V} (k : h.val a = some v) : a ∈ h.dom :=
  (h.hdom a).mpr (by simp [k])

def empty : ValueHeap A V := ⟨∅, fun _ => none, by simp⟩

/-- Erase the stored values, keeping the keys in Krishnaswami's original heap. -/
def shape (h : ValueHeap A V) : Heap A :=
  ⟨h.dom, fun a => (h.val a).map fun _ => Val.num 0, by simp [h.hdom]⟩

section Rename

variable [Nominal A V]

instance : SMul (FinPerm A) (ValueHeap A V) where
  smul π h := ⟨h.dom.map π.toEmbedding, fun a => (h.val (π⁻¹ a)).map (π • ·),
    fun a => by rw [FinPerm.mem_map, h.hdom, ne_eq, ne_eq, Option.map_eq_none_iff]⟩

@[simp] theorem smul_dom (π : FinPerm A) (h : ValueHeap A V) :
    (π • h).dom = h.dom.map π.toEmbedding := rfl

@[simp] theorem smul_val (π : FinPerm A) (h : ValueHeap A V) (a : A) :
    (π • h).val a = (h.val (π⁻¹ a)).map (π • ·) := rfl

instance : MulAction (FinPerm A) (ValueHeap A V) where
  one_smul h := ext fun a => by simp
  mul_smul π σ h := ext fun a => by simp [mul_inv_rev, Option.map_map, Function.comp_def, mul_smul]

theorem shape_smul (π : FinPerm A) (h : ValueHeap A V) :
    (π • h).shape = π • h.shape :=
  Heap.ext_val (funext fun a => by simp [shape, Option.map_map, Function.comp_def])

end Rename

variable [DecidableEq A]

def single (a : A) (v : V) : ValueHeap A V :=
  ⟨{a}, fun b => if b = a then some v else none, by simp⟩

/-- Left-biased union. The partial monoid uses it only on disjoint domains. -/
def union (h g : ValueHeap A V) : ValueHeap A V :=
  ⟨h.dom ∪ g.dom, fun a => (h.val a).or (g.val a), fun a => by
    rw [Finset.mem_union, h.hdom, g.hdom]
    cases h.val a <;> simp⟩

@[simp] theorem union_dom (h g : ValueHeap A V) : (union h g).dom = h.dom ∪ g.dom := rfl
@[simp] theorem union_val (h g : ValueHeap A V) (a : A) :
    (union h g).val a = (h.val a).or (g.val a) := rfl

def IsJoin (h g w : ValueHeap A V) : Prop := Disjoint h.dom g.dom ∧ w = union h g

/-- Domain together with the names contributed by each stored value. -/
def names (h : ValueHeap A V) (s : V → Finset A) : Finset A :=
  h.dom ∪ h.dom.biUnion fun a => (h.val a).elim ∅ s

end ValueHeap
end Silmaril.SSA.HeapSlice
