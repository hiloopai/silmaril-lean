module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.SelectBody.Defs

@[expose] public section

/-! # Tail-call bodies: the select profile with direct `return_call`

**Read-back profile.** `ReturnCallInstr` admits:
* every `SelectInstr` (`SelectBody`: `NumericBody` plus untyped `select`);
* direct tail calls `.returnCall x`, at every index, which the canonical builder prints as
  `return_call x`.

It is closed under `block` and `if` with an empty or numeric block type, nested arbitrarily, so
`return_call` may sit inside a numeric `block` or `if` arm.

**Indirect and reference tail calls are not in the profile.** `return_call_indirect` and
`return_call_ref` are outside it.

`ReturnCallFunctionsExports` is `NumericFunctionsExports`'s module shape with `ReturnCallInstr`
bodies. Indices, operand stacks, result types and tail-call type agreement are not checked: this
is a condition for canonical text read-back, not validation.
-/

namespace Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

open Silmaril Silmaril.Wasm

/-- `SelectInstr` and direct `return_call`, closed under `block` and `if`. -/
inductive ReturnCallInstr : Instr → Prop where
  | select {i : Instr} (h : SelectInstr i) : ReturnCallInstr i
  | returnCall (x : FuncIdx) : ReturnCallInstr (.returnCall x)
  | block {bt : BlockType} {body : List Instr} (hbt : BlockTypeOK bt)
      (h : ∀ j ∈ body, ReturnCallInstr j) : ReturnCallInstr (.block bt body)
  | if_ {bt : BlockType} {l r : List Instr} (hbt : BlockTypeOK bt)
      (hl : ∀ j ∈ l, ReturnCallInstr j) (hr : ∀ j ∈ r, ReturnCallInstr j) :
      ReturnCallInstr (.if_ bt l r)

/-- Numeric locals, a declared type in `ds`, and a `ReturnCallInstr` body. -/
def ReturnCallFunctionIn (ds : List NumericDecl) (f : Func) : Prop :=
  (∀ t ∈ f.locals, NumVal t) ∧ f.locals.length < 2 ^ 32 ∧
    (∀ i ∈ f.body, ReturnCallInstr i) ∧ ∃ ps rs, ds[f.type.toNat]? = some (ps, rs)

/-- `NumericFunctionsExports`'s module shape with `ReturnCallFunctionIn` functions. -/
def ReturnCallFunctionsExports (m : Wasm.Module) : Prop :=
  ∃ ds ims ms gs fs es, (∀ d ∈ ds, NumericDeclOK d) ∧
    (∀ im ∈ ims, NumericImportOK ds.length im) ∧ (∀ mt ∈ ms, mt.address = .i32) ∧
    (∀ g ∈ gs, NumConstGlobal g) ∧ (∀ f ∈ fs, ReturnCallFunctionIn ds f) ∧
    (∀ e ∈ es, NameOK e.name ∧ ExportKindOK e.index) ∧
    m = typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es

end Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
