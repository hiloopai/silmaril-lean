module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.CallGlobal.Defs

@[expose] public section

/-! # Numeric bodies: comparisons, tests, unary operators and conversions

**Read-back profile.** `NumericInstr` admits:
* #8609's `LocalStraightInstr` leaves: numeric constants, integer and float binary operators,
  and `local.get`/`local.set`/`local.tee`;
* integer and float comparisons (`intRelOp`, `floatRelOp`);
* `eqz` (`intTestOp _ .eqz`);
* float unary operators (`floatUnOp`);
* integer unary operators that the printer names (`intUnOp t op` with `intUnName t op`
  defined);
* numeric conversions (`convert`);
* direct calls (`call x`), at every index.

It is closed under `block` and `if` with an empty or numeric block type, nested arbitrarily.
Every added leaf is a production `Nullary` instruction, printed as one keyword.

`NumericFunctionsExports` is `CallFunctionsExports`'s module shape with `NumericInstr` bodies.

`select` is not in this profile. The canonical sequence parser reads only the untyped form
(`SelectParse`), and that is not composed into this profile.

Indices, operand stacks and result types are not checked: this is a condition for canonical text
read-back, not validation.
-/

namespace Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

open Silmaril Silmaril.Wasm

/-- Numeric leaves, comparisons, tests, unary operators, conversions and calls, closed under
`block` and `if`. -/
inductive NumericInstr : Instr → Prop where
  | leaf {i : Instr} (h : LocalStraightInstr i) : NumericInstr i
  | intRelOp (t : IntType) (op : IntRelOp) : NumericInstr (.intRelOp t op)
  | floatRelOp (t : FloatType) (op : FloatRelOp) : NumericInstr (.floatRelOp t op)
  | eqz (t : IntType) : NumericInstr (.intTestOp t .eqz)
  | floatUnOp (t : FloatType) (op : FloatUnOp) : NumericInstr (.floatUnOp t op)
  | intUnOp (t : IntType) (op : IntUnOp) (h : (Text.Core.intUnName t op).isSome) :
      NumericInstr (.intUnOp t op)
  | convert (op : ConvertOp) : NumericInstr (.convert op)
  | call (x : FuncIdx) : NumericInstr (.call x)
  | block {bt : BlockType} {body : List Instr} (hbt : BlockTypeOK bt)
      (h : ∀ j ∈ body, NumericInstr j) : NumericInstr (.block bt body)
  | if_ {bt : BlockType} {l r : List Instr} (hbt : BlockTypeOK bt)
      (hl : ∀ j ∈ l, NumericInstr j) (hr : ∀ j ∈ r, NumericInstr j) : NumericInstr (.if_ bt l r)

/-- Numeric locals, a declared type in `ds`, and a `NumericInstr` body. -/
def NumericFunctionIn (ds : List NumericDecl) (f : Func) : Prop :=
  (∀ t ∈ f.locals, NumVal t) ∧ f.locals.length < 2 ^ 32 ∧
    (∀ i ∈ f.body, NumericInstr i) ∧ ∃ ps rs, ds[f.type.toNat]? = some (ps, rs)

/-- `CallFunctionsExports`'s module shape with `NumericFunctionIn` functions. -/
def NumericFunctionsExports (m : Wasm.Module) : Prop :=
  ∃ ds ims ms gs fs es, (∀ d ∈ ds, NumericDeclOK d) ∧
    (∀ im ∈ ims, NumericImportOK ds.length im) ∧ (∀ mt ∈ ms, mt.address = .i32) ∧
    (∀ g ∈ gs, NumConstGlobal g) ∧ (∀ f ∈ fs, NumericFunctionIn ds f) ∧
    (∀ e ∈ es, NameOK e.name ∧ ExportKindOK e.index) ∧
    m = typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es

end Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
