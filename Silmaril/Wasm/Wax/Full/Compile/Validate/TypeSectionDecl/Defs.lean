module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.TypeSectionCore.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.SubtypeDecl.Defs

@[expose] public section

/-! # The type section, with no Boolean subtyping

`TypeSectionCore`'s `TypeSectionOkC` states supertype matching declaratively (`CoreSuperOk`),
but keeps two Boolean subtyping relations inside it: value matching `E.valSub` (in
`FieldSubOk` and `CoreSuperOk`) and defined-type matching `E.defSub` (the `hsub` of
`SuperExtOk`). Here both are replaced by their declarative forms from `SubtypeDecl`, field for
field otherwise:

* `ValSub E t u` for `E.valSub t u = true`;
* `DefSubD E x y`, the declared-supertype path to an equivalent type
  (`∃ z, Up E x z ∧ E.eqv z y = true`), for `E.defSub x y = true`.

`E.eqv`, the checker's canonical-class test, is kept as written.

* `FieldSubOkD`, `CoreSuperOkD`: `FieldSubOk`, `CoreSuperOk` with `ValSub`;
* `ClauseSubD`, `SuperExtOkD`: `ClauseSub`, `SuperExtOk` with `DefSubD`;
* `TypeDefOkD`, `GroupsOkD`, `TypeSectionOkD`: `TypeDefOkC`, `GroupsOkC`, `TypeSectionOkC`
  over these.

`TypeSectionDecl.Thms` proves `checkTypes gs = .ok () ↔ TypeSectionOkD gs` with no premise.
-/

namespace Silmaril.Wasm.Wax.Full.Validate

open Target

/-- Defined-type matching: a declared-supertype path from `x` to a type equivalent to `y`. -/
def DefSubD (E : TypeEnv) (x y : Nat) : Prop := ∃ z, TypeEnv.Up E x z ∧ E.eqv z y = true

/-- `FieldSubOk` with `ValSub`. -/
def FieldSubOkD (E : TypeEnv) (f g : BFieldType) : Prop :=
  f.mutable = g.mutable ∧
  match f.typ, g.typ with
  | .packed p, .packed q => p = q
  | .value t, .value u => ValSub E t u ∧ (f.mutable = true → ValSub E u t)
  | _, _ => False

/-- `CoreSuperOk` with `ValSub`. -/
def CoreSuperOkD (E : TypeEnv) (s t : BSubType) : Prop :=
  match s.typ, t.typ with
  | .func f, .func g =>
    ((sigOf f).1.length = (sigOf g).1.length ∧
      ∀ i (h₁ : i < (sigOf f).1.length) (h₂ : i < (sigOf g).1.length),
        ValSub E (sigOf g).1[i] (sigOf f).1[i]) ∧
    ((sigOf f).2.length = (sigOf g).2.length ∧
      ∀ i (h₁ : i < (sigOf f).2.length) (h₂ : i < (sigOf g).2.length),
        ValSub E (sigOf f).2[i] (sigOf g).2[i])
  | .struct fs, .struct gs =>
    ∃ hw : gs.size ≤ fs.size, ∀ i (h : i < gs.size), FieldSubOkD E fs[i].2 gs[i].2
  | .array f, .array g => FieldSubOkD E f g
  | .cont _, .cont _ => True
  | _, _ => False

/-- `ClauseSub` with `DefSubD`. -/
def ClauseSubD (E : TypeEnv) : Option Nat → Option Nat → Prop
  | none, none => True
  | some a, some b => DefSubD E a b
  | _, _ => False

/-- `SuperExtOk` with `DefSubD`. -/
def SuperExtOkD (E : TypeEnv) (s : BSubType) : Prop :=
  ∀ j, s.supertype = some j → ∃ t, E.types[j]? = some t ∧ t.final = false ∧
    (match s.typ, t.typ with
     | .cont a, .cont b => DefSubD E a b
     | .cont _, _ | _, .cont _ => False
     | _, _ => True) ∧
    ClauseSubD E s.descriptor t.descriptor ∧ ClauseSubD E s.describes t.describes

/-- `TypeDefOkC`, with no Boolean subtyping. -/
structure TypeDefOkD (E : TypeEnv) (stop x : Nat) (s : BSubType) : Prop where
  /-- Every type index the definition mentions is in its group or an earlier one. -/
  refsInScope : ∀ y ∈ subIdx s, y < stop
  /-- The supertype comes earlier. -/
  superBefore : ∀ y, s.supertype = some y → y < x
  /-- The supertype is defined, and the composite types match (`CoreSuperOkD`). -/
  superMatch : ∀ y, s.supertype = some y → ∃ t, E.types[y]? = some t ∧ CoreSuperOkD E s t
  /-- A `cont` type wraps a function type. -/
  cont : ContDefOk E.types s
  /-- The supertype rules of continuations and descriptors (`SuperExtOkD`). -/
  superExt : SuperExtOkD E s

/-- `GroupsOkC` over `TypeDefOkD`. -/
def GroupsOkD (E : TypeEnv) : Nat → List BRecType → Prop
  | _, [] => True
  | base, g :: gs =>
    (∀ j (h : j < g.size), TypeDefOkD E (base + g.size) (base + j) g[j].2) ∧
      RecGroupDescriptorsOk base (g.map (·.2)) ∧ GroupsOkD E (base + g.size) gs

/-- `TypeSectionOkC` over `GroupsOkD`. -/
def TypeSectionOkD (gs : List BRecType) : Prop :=
  GroupsOkD (TypeEnv.ofGroups gs) 0 (gs.map eraseRec)

end Silmaril.Wasm.Wax.Full.Validate
