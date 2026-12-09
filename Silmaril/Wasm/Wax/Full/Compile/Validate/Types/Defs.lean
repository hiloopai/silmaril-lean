module

public import Silmaril.Wasm.Wax.Full.Compile.Target.Types.Defs

@[expose] public section

/-! # Wax full target validation: type definitions outside the certified core

Rules on type definitions that `Silmaril.Wasm.Module` cannot represent, from
`src/lib-wasm/validation.ml` of ocsigen/wax `v0.3.0` (commit
`a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047`):

* **Descriptor clauses** (custom descriptors), checked per recursion group after
  resolution:
  - `descriptor $y` and `describes $x` name a member of the same recursion group;
  - the two clauses are reciprocal;
  - a type and its descriptor are both final or both open;
  - the described type comes before its descriptor;
  - both types are structs.
* **Continuation types** (stack switching): `cont $y` wraps a function type.
* **Declared supertypes**, the parts specific to these proposals:
  - the supertype is not final;
  - a `cont` type's supertype is a `cont` type whose function type is a supertype;
  - a type has a descriptor exactly when its supertype does, and the descriptor is a
    subtype of the supertype's descriptor; likewise for `describes`.
* **Heap types**: `type $x` and `exact $x` name a defined type.

Indices are absolute type indices (the binary instance). A recursion group `g` starting
at index `base` defines `base`, …, `base + g.size - 1`.

The subtyping between defined types is a parameter `hsub`, as in `Validate.Instr`. The
supertype rules for `func`, `struct` and `array` bodies are Core 3.0 GC rules. They are
not repeated here; they belong to the certified Core validator once T7 bridges these
types to `Silmaril.Wasm.Module`.

Each rule is a `Prop` with a `Bool` checker, and `Thms` proves that the checker decides
it.
-/

namespace Silmaril.Wasm.Wax.Full.Validate

open Target

/-- The composite type is a struct. -/
def BCompType.isStruct : BCompType → Bool
  | .struct _ => true
  | _ => false

/-- The descriptor-clause rule for member `i` (the subtype `s`) of the recursion group
`g` at `base`. -/
structure DescriptorClauseOk (base : Nat) (g : Array BSubType) (i : Nat) (s : BSubType) :
    Prop where
  struct : (s.descriptor.isSome || s.describes.isSome) = true → BCompType.isStruct s.typ = true
  descriptor : ∀ y, s.descriptor = some y →
    ∃ d, base ≤ y ∧ g[y - base]? = some d ∧ d.describes = some (base + i) ∧ d.final = s.final
  describes : ∀ x, s.describes = some x →
    ∃ d, base ≤ x ∧ x - base < i ∧ g[x - base]? = some d ∧ d.descriptor = some (base + i)

/-- Every member of the recursion group satisfies the descriptor-clause rule. -/
def RecGroupDescriptorsOk (base : Nat) (g : Array BSubType) : Prop :=
  ∀ i (h : i < g.size), DescriptorClauseOk base g i g[i]

/-- Check `DescriptorClauseOk`. -/
def checkDescriptorClause (base : Nat) (g : Array BSubType) (i : Nat) (s : BSubType) : Bool :=
  (!(s.descriptor.isSome || s.describes.isSome) || BCompType.isStruct s.typ) &&
  (match s.descriptor with
   | none => true
   | some y => decide (base ≤ y) &&
       match g[y - base]? with
       | some d => d.describes == some (base + i) && d.final == s.final
       | none => false) &&
  (match s.describes with
   | none => true
   | some x => decide (base ≤ x) && decide (x - base < i) &&
       match g[x - base]? with
       | some d => d.descriptor == some (base + i)
       | none => false)

/-- Check `RecGroupDescriptorsOk`. -/
def checkRecGroupDescriptors (base : Nat) (g : Array BSubType) : Bool :=
  (List.finRange g.size).all fun i => checkDescriptorClause base g i g[i]

/-- `cont $y` wraps a function type defined in `types`. -/
def ContDefOk (types : Array BSubType) (s : BSubType) : Prop :=
  ∀ y, s.typ = .cont y → ∃ d f, types[y]? = some d ∧ d.typ = .func f

/-- Check `ContDefOk`. -/
def checkContDef (types : Array BSubType) (s : BSubType) : Bool :=
  match s.typ with
  | .cont y =>
    match types[y]? with
    | some { typ := .func _, .. } => true
    | _ => false
  | _ => true

/-- Two optional clause targets agree under subtyping: both absent, or both present
and related. -/
def ClauseSub (hsub : Nat → Nat → Bool) : Option Nat → Option Nat → Prop
  | none, none => True
  | some a, some b => hsub a b = true
  | _, _ => False

/-- The supertype rules specific to these proposals, for a type `s` defined in `types`
(that is, with its supertype among them). -/
def SuperExtOk (types : Array BSubType) (hsub : Nat → Nat → Bool) (s : BSubType) : Prop :=
  ∀ j, s.supertype = some j → ∃ t, types[j]? = some t ∧ t.final = false ∧
    (match s.typ, t.typ with
     | .cont a, .cont b => hsub a b = true
     | .cont _, _ | _, .cont _ => False
     | _, _ => True) ∧
    ClauseSub hsub s.descriptor t.descriptor ∧ ClauseSub hsub s.describes t.describes

/-- Check `ClauseSub`. -/
def checkClauseSub (hsub : Nat → Nat → Bool) : Option Nat → Option Nat → Bool
  | none, none => true
  | some a, some b => hsub a b
  | _, _ => false

/-- Check `SuperExtOk`. -/
def checkSuperExt (types : Array BSubType) (hsub : Nat → Nat → Bool) (s : BSubType) : Bool :=
  match s.supertype with
  | none => true
  | some j =>
    match types[j]? with
    | none => false
    | some t =>
      !t.final &&
      (match s.typ, t.typ with
       | .cont a, .cont b => hsub a b
       | .cont _, _ | _, .cont _ => false
       | _, _ => true) &&
      checkClauseSub hsub s.descriptor t.descriptor &&
      checkClauseSub hsub s.describes t.describes

/-- A heap type names only defined types. -/
def HeapTypeOk (types : Array BSubType) : HeapType Nat → Prop
  | .type x | .exact x => x < types.size
  | _ => True

/-- Check `HeapTypeOk`. -/
def checkHeapType (types : Array BSubType) : HeapType Nat → Bool
  | .type x | .exact x => decide (x < types.size)
  | _ => true

end Silmaril.Wasm.Wax.Full.Validate
