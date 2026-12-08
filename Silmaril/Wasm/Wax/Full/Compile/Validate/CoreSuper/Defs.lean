module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.Module.Defs

@[expose] public section

/-! # Core supertype matching, declaratively

`Validate.coreSuperOk` (`Module.Defs`) is the executable 3.0 part of supertype matching: the
composite type of a declared subtype `s` must match that of its supertype `t`. This module
states the same rule as a proposition, as the Wasm 3.0 specification states it, over the
type environment's value subtyping `E.valSub` (the subtyping relation itself, kept Boolean):

* `FieldSubOk E f g`: field `f` matches field `g`. Mutability is equal. Packed storage types
  are equal. Value storage types are covariant, `f ≤ g`, and also contravariant, `g ≤ f`,
  when the field is mutable.
* `CoreSuperOk E s t`, by composite type:
  - `func`: parameters are contravariant and results covariant, pointwise, with the same
    arities;
  - `struct`: width and depth. `t` has no more fields than `s`, and each of `t`'s fields is
    matched by `s`'s field at the same index;
  - `array`: the element fields match;
  - `cont` against `cont`: no condition here (the `cont` rule is `SuperExtOk`);
  - any other pairing: never.

`CoreSuper.Thms` proves that the checker accepts exactly when these hold (`fieldSub_iff`,
`coreSuperOk_iff`).
-/

namespace Silmaril.Wasm.Wax.Full.Validate

open Target

/-- Field matching: equal mutability, equal packed types, covariant values (invariant when
mutable). -/
def FieldSubOk (E : TypeEnv) (f g : BFieldType) : Prop :=
  f.mutable = g.mutable ∧
  match f.typ, g.typ with
  | .packed p, .packed q => p = q
  | .value t, .value u => E.valSub t u = true ∧ (f.mutable = true → E.valSub u t = true)
  | _, _ => False

/-- The 3.0 composite-type rule of supertype matching: `s`'s composite type matches `t`'s. -/
def CoreSuperOk (E : TypeEnv) (s t : BSubType) : Prop :=
  match s.typ, t.typ with
  | .func f, .func g =>
    ((sigOf f).1.length = (sigOf g).1.length ∧
      ∀ i (h₁ : i < (sigOf f).1.length) (h₂ : i < (sigOf g).1.length),
        E.valSub (sigOf g).1[i] (sigOf f).1[i] = true) ∧
    ((sigOf f).2.length = (sigOf g).2.length ∧
      ∀ i (h₁ : i < (sigOf f).2.length) (h₂ : i < (sigOf g).2.length),
        E.valSub (sigOf f).2[i] (sigOf g).2[i] = true)
  | .struct fs, .struct gs =>
    ∃ hw : gs.size ≤ fs.size, ∀ i (h : i < gs.size), FieldSubOk E fs[i].2 gs[i].2
  | .array f, .array g => FieldSubOk E f g
  | .cont _, .cont _ => True
  | _, _ => False

end Silmaril.Wasm.Wax.Full.Validate
