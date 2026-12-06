module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.BlockBody.Defs

@[expose] public section

/-! # `loop`, branches and integer comparisons

**Read-back profile.** `LoopInstr` extends #8613's `BlockInstr` with `loop`, `br l`, `br_if l`
(any relative depth `l`) and every `intRelOp`. In production, `br`/`br_if` are context-independent
for read-back: `instructionSyntax?` prints the raw depth (the builder's anonymous `none` labels
are never consulted) and `parseInstructionsFuel?` reads it back with `parseIndex?`. So the
read-back condition carries **no** branch assumption. `LoopFunctionsExports` is #8613's profile
with `LoopInstr` bodies.

**Branch scope, separate and not required by read-back.** `InScope n i` says every branch in `i`
targets one of `n` enclosing labels, each `block`/`loop`/`if` adding one. It has a constructor for
each `LoopInstr` form only; any other instruction (`return`, `br_table`, `br_on_*`, …) has no
derivation, so `InScope` is false there and says nothing about it. `BranchesInScope f` starts a
function body at depth **1**, for the implicit function label of the specification
(`Validation/Modules.lean`: function bodies are typed under `labels := [results]`). This is label
scope only, not validation: operand stacks and branch result types are not checked.

**Canonical-parser boundary.** `br_table` is excluded from this profile: `instructionSyntax?`
emits `br_table l* l`, but the canonical sequence parser `parseInstructionsFuel?` has no
`br_table` case, so the token falls to `parseNullary? "br_table"`, which is `none`, and
`parseCanonical?` rejects any tree containing it. `parseSupported?` then falls back to
`Source.module?`, which does have a `br_table` case. The read-back theorems here go through the
canonical parser only, so they cannot cover `br_table`; read-back through the fallback is outside
this file.
-/

namespace Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

open Silmaril Silmaril.Wasm

/-- #8613's instructions, plus `loop`, `br`, `br_if` and integer comparisons. -/
inductive LoopInstr : Instr → Prop where
  | leaf {i : Instr} (h : LocalStraightInstr i) : LoopInstr i
  | intRelOp (t : IntType) (op : IntRelOp) : LoopInstr (.intRelOp t op)
  | br (l : LabelIdx) : LoopInstr (.br l)
  | brIf (l : LabelIdx) : LoopInstr (.brIf l)
  | block {bt : BlockType} {body : List Instr} (hbt : BlockTypeOK bt)
      (h : ∀ j ∈ body, LoopInstr j) : LoopInstr (.block bt body)
  | loop {bt : BlockType} {body : List Instr} (hbt : BlockTypeOK bt)
      (h : ∀ j ∈ body, LoopInstr j) : LoopInstr (.loop bt body)
  | if_ {bt : BlockType} {l r : List Instr} (hbt : BlockTypeOK bt)
      (hl : ∀ j ∈ l, LoopInstr j) (hr : ∀ j ∈ r, LoopInstr j) : LoopInstr (.if_ bt l r)

/-- Numeric locals, a declared type in `ds`, and a `LoopInstr` body. -/
def LoopFunctionIn (ds : List NumericDecl) (f : Func) : Prop :=
  (∀ t ∈ f.locals, NumVal t) ∧ f.locals.length < 2 ^ 32 ∧
    (∀ i ∈ f.body, LoopInstr i) ∧ ∃ ps rs, ds[f.type.toNat]? = some (ps, rs)

/-- `BlockFunctionsExports` with `LoopFunctionIn` functions. -/
def LoopFunctionsExports (m : Wasm.Module) : Prop :=
  ∃ ds ims ms gs fs es, (∀ d ∈ ds, NumericDeclOK d) ∧
    (∀ im ∈ ims, NumericImportOK ds.length im) ∧ (∀ mt ∈ ms, mt.address = .i32) ∧
    (∀ g ∈ gs, NumConstGlobal g) ∧ (∀ f ∈ fs, LoopFunctionIn ds f) ∧
    (∀ e ∈ es, NameOK e.name ∧ ExportKindOK e.index) ∧
    m = typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es

/-- Every branch targets one of `n` enclosing labels; defined on `LoopInstr` forms only. -/
inductive InScope : Nat → Instr → Prop where
  | leaf {n : Nat} {i : Instr} (h : LocalStraightInstr i) : InScope n i
  | intRelOp {n : Nat} (t : IntType) (op : IntRelOp) : InScope n (.intRelOp t op)
  | br {n : Nat} {l : LabelIdx} (h : l.toNat < n) : InScope n (.br l)
  | brIf {n : Nat} {l : LabelIdx} (h : l.toNat < n) : InScope n (.brIf l)
  | block {n : Nat} {bt : BlockType} {body : List Instr} (h : ∀ j ∈ body, InScope (n + 1) j) :
      InScope n (.block bt body)
  | loop {n : Nat} {bt : BlockType} {body : List Instr} (h : ∀ j ∈ body, InScope (n + 1) j) :
      InScope n (.loop bt body)
  | if_ {n : Nat} {bt : BlockType} {l r : List Instr} (hl : ∀ j ∈ l, InScope (n + 1) j)
      (hr : ∀ j ∈ r, InScope (n + 1) j) : InScope n (.if_ bt l r)

/-- A function body's branches stay within its labels, counting the implicit function label. -/
def BranchesInScope (f : Func) : Prop :=
  ∀ i ∈ f.body, InScope 1 i

end Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
