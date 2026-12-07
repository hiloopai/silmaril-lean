module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.NumericBody.Defs

@[expose] public section

/-! # Select bodies: the numeric profile with untyped `select`

**Read-back profile.** `SelectInstr` admits:
* every `NumericInstr` (`NumericBody`);
* untyped `select` (`.select none`), which the canonical builder prints as the one keyword
  `select`.

It is closed under `block` and `if` with an empty or numeric block type, nested arbitrarily, so
`select` may sit inside a numeric `block` or `if` arm.

**Typed `select` is not in the profile.** `.select (some ts)` prints as
`select (result …)`, which the canonical sequence parser rejects (`SelectParse`).

`SelectFunctionsExports` is `NumericFunctionsExports`'s module shape with `SelectInstr` bodies.
Indices, operand stacks and result types are not checked: this is a condition for canonical text
read-back, not validation.
-/

namespace Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

open Silmaril Silmaril.Wasm

/-- `NumericInstr` and untyped `select`, closed under `block` and `if`. -/
inductive SelectInstr : Instr → Prop where
  | numeric {i : Instr} (h : NumericInstr i) : SelectInstr i
  | select : SelectInstr (.select none)
  | block {bt : BlockType} {body : List Instr} (hbt : BlockTypeOK bt)
      (h : ∀ j ∈ body, SelectInstr j) : SelectInstr (.block bt body)
  | if_ {bt : BlockType} {l r : List Instr} (hbt : BlockTypeOK bt)
      (hl : ∀ j ∈ l, SelectInstr j) (hr : ∀ j ∈ r, SelectInstr j) : SelectInstr (.if_ bt l r)

/-- Numeric locals, a declared type in `ds`, and a `SelectInstr` body. -/
def SelectFunctionIn (ds : List NumericDecl) (f : Func) : Prop :=
  (∀ t ∈ f.locals, NumVal t) ∧ f.locals.length < 2 ^ 32 ∧
    (∀ i ∈ f.body, SelectInstr i) ∧ ∃ ps rs, ds[f.type.toNat]? = some (ps, rs)

/-- `NumericFunctionsExports`'s module shape with `SelectFunctionIn` functions. -/
def SelectFunctionsExports (m : Wasm.Module) : Prop :=
  ∃ ds ims ms gs fs es, (∀ d ∈ ds, NumericDeclOK d) ∧
    (∀ im ∈ ims, NumericImportOK ds.length im) ∧ (∀ mt ∈ ms, mt.address = .i32) ∧
    (∀ g ∈ gs, NumConstGlobal g) ∧ (∀ f ∈ fs, SelectFunctionIn ds f) ∧
    (∀ e ∈ es, NameOK e.name ∧ ExportKindOK e.index) ∧
    m = typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es

end Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
