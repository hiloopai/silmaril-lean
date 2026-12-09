module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.Subtype.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.Module.Defs

@[expose] public section

/-! # Iso-recursive type equality, declaratively

`TypeEnv.eqv` (`Subtype.Defs`) compares canonical classes computed by `canonTable`. Here the
same equivalence is stated without `canonTable`, `eqv` or canonical keys.

* `HeapRel`, `ValRel`, `StorageRel`, `FieldRel`, `CompRel`, `OptRel`, `SubRel r s t`: `s`
  and `t` have the same structure, constructor by constructor, ignoring parameter and field
  names, with every pair of type references at corresponding places related by `r`.
* `base L`: the number of types in the groups `L`.
* `TypeEq G x y`: types `x` and `y` of the section `G` sit at the same position `q` of
  groups `g₁` (after `L₁`) and `g₂` (after `L₂`) of equal size, and the groups' members are
  pairwise `SubRel`-related, where a reference `a` of `g₁` matches a reference `c` of `g₂` when
  - both are earlier types (`a < base L₁`, `c < base L₂`) and `TypeEq G a c`, or
  - both are in their own group, at the same relative position.

  `TypeEq` is defined by well-founded recursion on `x`: an earlier type is a smaller index.
* `RefsInScope G`: every reference of a member of a group is to that group or an earlier one
  (the `refsInScope` field of `TypeSection.TypeDefOk`).

`CanonDecl.Thms` proves `(TypeEnv.ofGroups G).eqv x y = true ↔ TypeEq G x y` under
`RefsInScope G`.
-/

namespace Silmaril.Wasm.Wax.Full.Validate

open Target

section Rel
variable (r : Nat → Nat → Prop)

/-- Heap types of the same shape, with references related by `r`. -/
def HeapRel : HeapType Nat → HeapType Nat → Prop
  | .type a, .type c | .exact a, .exact c => r a c
  | .type _, _ | .exact _, _ | _, .type _ | _, .exact _ => False
  | a, c => a = c

/-- Value types of the same shape. -/
def ValRel : BValType → BValType → Prop
  | .ref a, .ref c => a.nullable = c.nullable ∧ HeapRel r a.typ c.typ
  | .ref _, _ | _, .ref _ => False
  | a, c => a = c

/-- Storage types of the same shape. -/
def StorageRel : BStorageType → BStorageType → Prop
  | .value a, .value c => ValRel r a c
  | .packed p, .packed q => p = q
  | _, _ => False

/-- Field types of the same shape. -/
def FieldRel (f g : BFieldType) : Prop := f.mutable = g.mutable ∧ StorageRel r f.typ g.typ

/-- Arrays of equal size, related pointwise. -/
def ArrRel {α β : Type} (R : α → β → Prop) (xs : Array α) (ys : Array β) : Prop :=
  xs.size = ys.size ∧ ∀ i (h₁ : i < xs.size) (h₂ : i < ys.size), R xs[i] ys[i]

/-- Composite types of the same shape; names are ignored. -/
def CompRel : BCompType → BCompType → Prop
  | .func f, .func g =>
    ArrRel (fun p q => ValRel r p.2 q.2) f.params g.params ∧ ArrRel (ValRel r) f.results g.results
  | .struct fs, .struct gs => ArrRel (fun p q => FieldRel r p.2 q.2) fs gs
  | .array f, .array g => FieldRel r f g
  | .cont a, .cont c => r a c
  | _, _ => False

/-- Optional references, both absent or related. -/
def OptRel : Option Nat → Option Nat → Prop
  | none, none => True
  | some a, some c => r a c
  | _, _ => False

/-- Subtypes of the same shape: composite types, finality, supertype and descriptor clauses. -/
def SubRel (s t : BSubType) : Prop :=
  CompRel r s.typ t.typ ∧ OptRel r s.supertype t.supertype ∧ s.final = t.final ∧
    OptRel r s.descriptor t.descriptor ∧ OptRel r s.describes t.describes

end Rel

/-- The number of types in the groups `L`. -/
def base (L : List BRecType) : Nat := (L.flatMap fun g => g.toList.map (·.2)).length

/-- **Iso-recursive type equality** of types `x` and `y` of the section `G`. -/
def TypeEq (G : List BRecType) (x y : Nat) : Prop :=
  ∃ L₁ g₁ R₁ L₂ g₂ R₂ q, G = L₁ ++ g₁ :: R₁ ∧ G = L₂ ++ g₂ :: R₂ ∧
    g₁.size = g₂.size ∧ q < g₁.size ∧ x = base L₁ + q ∧ y = base L₂ + q ∧
    ∀ j (h₁ : j < g₁.size) (h₂ : j < g₂.size), SubRel (fun a c =>
      (∃ _ : a < x, a < base L₁ ∧ c < base L₂ ∧ TypeEq G a c) ∨
      (base L₁ ≤ a ∧ a < base L₁ + g₁.size ∧ base L₂ ≤ c ∧
        c < base L₂ + g₂.size ∧ a - base L₁ = c - base L₂)) g₁[j].2 g₂[j].2
termination_by x
decreasing_by assumption

/-- Every reference of a group's member is to that group or an earlier one. -/
def RefsInScope (G : List BRecType) : Prop :=
  ∀ L g R, G = L ++ g :: R → ∀ j (h : j < g.size), ∀ y ∈ subIdx g[j].2,
    y < base L + g.size

end Silmaril.Wasm.Wax.Full.Validate
