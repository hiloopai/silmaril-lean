module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.TypeSectionCore.Thms

/-! # The type section with declarative supertype matching: tests

Each section is decided by the production `checkTypes` (kernel-evaluated) and turned into,
or refuted as, `TypeSectionOkC` by `checkTypes_ok_iff_core`:
* a descriptor group (`$s` with descriptor `$d`) beside a function type: accepted;
* the struct subtype `{i32, i64}` of `{i32}` (width): accepted, and its `superMatch` field
  read as `CoreSuperOk` for that concrete subtype (`widen_superMatch`);
* the struct subtype `{i32}` of `{i32, i64}` (a dropped field) and `{f64}` of `{i32}` (an
  unrelated immutable field type): both rejected, i.e. `¬ TypeSectionOkC`.

Only the dropped-field (width) case is also refuted directly at the declarative rule
`CoreSuperOk` (the final `example`); the depth case is refuted at `TypeSectionOkC` only. -/

namespace Silmaril.Wasm.Wax.Full.Validate.TypeSectionCoreTests

open Silmaril.Wasm.Wax.Full.Target Silmaril.Wasm.Wax.Full.Validate

theorem ok_of_toBool {e : Except String Unit} (h : e.toBool = true) : e = .ok () := by
  cases e with
  | error _ => simp [Except.toBool] at h
  | ok u => rfl

theorem toBool_of_ok {e : Except String Unit} (h : e = .ok ()) : e.toBool = true := by
  subst h; rfl

def sT : BSubType :=
  { typ := .struct #[], supertype := none, final := true, descriptor := some 1, describes := none }
def dT : BSubType :=
  { typ := .struct #[], supertype := none, final := true, descriptor := none, describes := some 0 }
def fnT : BSubType :=
  { typ := .func { params := #[(none, .i32)], results := #[.i32] }, supertype := none, final := true }

/-- A descriptor group, then a function type. -/
def descTypes : List BRecType := [#[(none, sT), (none, dT)], #[(none, fnT)]]

/-- An immutable field. -/
def fld (t : BValType) : Option String × BFieldType := (none, ⟨false, .value t⟩)

/-- An open struct type with the given fields, and a final subtype of type 0. -/
def stOpen (fs : List (Option String × BFieldType)) : BSubType :=
  { typ := .struct fs.toArray, supertype := none, final := false }
def stSub (fs : List (Option String × BFieldType)) : BSubType :=
  { typ := .struct fs.toArray, supertype := some 0, final := true }

/-- `{i32}` then `{i32, i64}` as its subtype (width). -/
def widen : List BRecType := [#[(none, stOpen [fld .i32])], #[(none, stSub [fld .i32, fld .i64])]]
/-- `{i32, i64}` then `{i32}` as its subtype: a dropped field. -/
def narrow : List BRecType := [#[(none, stOpen [fld .i32, fld .i64])], #[(none, stSub [fld .i32])]]
/-- `{i32}` then `{f64}` as its subtype: an unrelated field type. -/
def depthBad : List BRecType := [#[(none, stOpen [fld .i32])], #[(none, stSub [fld .f64])]]

theorem descTypes_ok : TypeSectionOkC descTypes :=
  (checkTypes_ok_iff_core _).mp (ok_of_toBool (by decide +kernel))

theorem widen_ok : TypeSectionOkC widen :=
  (checkTypes_ok_iff_core _).mp (ok_of_toBool (by decide +kernel))

/-- The supertype field of the subtype `{i32, i64}` in `widen`, read declaratively: its
composite type matches type 0's under `CoreSuperOk`. -/
theorem widen_superMatch :
    ∃ t, (TypeEnv.ofGroups widen).types[0]? = some t ∧
      CoreSuperOk (TypeEnv.ofGroups widen) (stSub [fld .i32, fld .i64]) t := by
  have h := widen_ok.2.2.1 0 (by decide +kernel)
  obtain ⟨t, ht, hc⟩ := h.superMatch 0 (by decide +kernel)
  have hm : ((eraseRec #[(none, stSub [fld .i32, fld .i64])])[0]'(by decide +kernel)).2 =
      stSub [fld .i32, fld .i64] := by
    decide +kernel
  exact ⟨t, ht, hm ▸ hc⟩

theorem narrow_not : ¬ TypeSectionOkC narrow := fun h => by
  have := toBool_of_ok ((checkTypes_ok_iff_core _).mpr h)
  revert this; decide +kernel

theorem depthBad_not : ¬ TypeSectionOkC depthBad := fun h => by
  have := toBool_of_ok ((checkTypes_ok_iff_core _).mpr h)
  revert this; decide +kernel

/-- The width failure, at the declarative rule itself: a struct with one field never matches
one with two. -/
example (E : TypeEnv) : ¬ CoreSuperOk E (stSub [fld .i32]) (stOpen [fld .i32, fld .i64]) :=
  fun ⟨hw, _⟩ => absurd hw (by decide)

end Silmaril.Wasm.Wax.Full.Validate.TypeSectionCoreTests
