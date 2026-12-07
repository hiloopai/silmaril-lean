module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.ReturnCallBody.Defs
public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.CallGlobal.Defs

@[expose] public section

/-! # Fast-path bodies: the union of the canonical fast-path leaf families

**Read-back profile.** `FastInstr` admits:
* every `ReturnCallInstr` (`ReturnCallBody`): numeric instructions, untyped `select`, direct
  `return_call`, nested in numeric `block`/`if`;
* every `CallInstr` (`CallGlobal`): `global.get`/`global.set`, `return`, `br`/`br_if`, `call`,
  nested in numeric `block`/`loop`/`if`;
* `nop`, `unreachable` and `drop`, which the canonical sequence parser decodes as nullary
  keywords.

It is closed under `block`, `loop` and `if` with an empty or numeric block type, all together.
So, for example, a `loop` around `select`, or `return_call` beside `global.set`, is in the
profile, though in neither of the two it extends.

`FastFunctionsExports` is the common module shape of `ReturnCallFunctionsExports` and
`CallFunctionsExports`, with `FastInstr` bodies.

**Not in the profile:** memory instructions, indirect and reference calls, `br_table` and typed
`select`. Indices, labels, operand stacks and result types are not checked: this is a condition
for canonical text read-back, not validation.
-/

namespace Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

open Silmaril Silmaril.Wasm

/-- `ReturnCallInstr`, `CallInstr`, `nop`, `unreachable` and `drop`, closed under `block`,
`loop` and `if`. -/
inductive FastInstr : Instr → Prop where
  | returnCall {i : Instr} (h : ReturnCallInstr i) : FastInstr i
  | call {i : Instr} (h : CallInstr i) : FastInstr i
  | nop : FastInstr .nop
  | unreachable : FastInstr .unreachable
  | drop : FastInstr .drop
  | block {bt : BlockType} {body : List Instr} (hbt : BlockTypeOK bt)
      (h : ∀ j ∈ body, FastInstr j) : FastInstr (.block bt body)
  | loop {bt : BlockType} {body : List Instr} (hbt : BlockTypeOK bt)
      (h : ∀ j ∈ body, FastInstr j) : FastInstr (.loop bt body)
  | if_ {bt : BlockType} {l r : List Instr} (hbt : BlockTypeOK bt)
      (hl : ∀ j ∈ l, FastInstr j) (hr : ∀ j ∈ r, FastInstr j) : FastInstr (.if_ bt l r)

/-- Numeric locals, a declared type in `ds`, and a `FastInstr` body. -/
def FastFunctionIn (ds : List NumericDecl) (f : Func) : Prop :=
  (∀ t ∈ f.locals, NumVal t) ∧ f.locals.length < 2 ^ 32 ∧
    (∀ i ∈ f.body, FastInstr i) ∧ ∃ ps rs, ds[f.type.toNat]? = some (ps, rs)

/-- The common module shape with `FastFunctionIn` functions. -/
def FastFunctionsExports (m : Wasm.Module) : Prop :=
  ∃ ds ims ms gs fs es, (∀ d ∈ ds, NumericDeclOK d) ∧
    (∀ im ∈ ims, NumericImportOK ds.length im) ∧ (∀ mt ∈ ms, mt.address = .i32) ∧
    (∀ g ∈ gs, NumConstGlobal g) ∧ (∀ f ∈ fs, FastFunctionIn ds f) ∧
    (∀ e ∈ es, NameOK e.name ∧ ExportKindOK e.index) ∧
    m = typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es

end Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
