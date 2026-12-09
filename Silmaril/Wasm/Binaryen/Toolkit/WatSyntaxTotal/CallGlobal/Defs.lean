module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.LoopBranch.Defs

@[expose] public section

/-! # `return`, `call` and global access

**Read-back profile.** `CallInstr` extends #8618's `LoopInstr` with `return`, `call x`,
`global.get x` and `global.set x` at every index, closed under `block`/`loop`/`if`. As for
`br`/`br_if`, production prints and reads these indices raw (`indexSyntax?`/`parseIndex?`) with
no identifier context, so the read-back condition carries no index assumption.
`CallFunctionsExports` is #8618's profile with `CallInstr` bodies.

**Index scope, separate and not required by read-back.** `ScopeOK nf ng nl n i` checks every
function index `< nf`, global index `< ng`, local index `< nl` and branch depth `< n` in `i`, each
`block`/`loop`/`if` adding one label. `BodyInScope nf ng nl body` starts at depth 1, for the
implicit function label (as #8618's `BranchesInScope`). The counts are explicit: for a module
they are the imported plus defined functions and globals, and the parameters plus locals of the
function. Like #8618's `InScope`, `ScopeOK` has a constructor only for `CallInstr` forms, so it
fails outside them. It checks scope only, not validation: global mutability for `global.set`,
operand stacks and result types are not checked.
-/

namespace Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

open Silmaril Silmaril.Wasm

/-- #8618's instructions, plus `return`, `call`, `global.get` and `global.set`. -/
inductive CallInstr : Instr → Prop where
  | leaf {i : Instr} (h : LocalStraightInstr i) : CallInstr i
  | intRelOp (t : IntType) (op : IntRelOp) : CallInstr (.intRelOp t op)
  | br (l : LabelIdx) : CallInstr (.br l)
  | brIf (l : LabelIdx) : CallInstr (.brIf l)
  | return_ : CallInstr .return_
  | call (x : FuncIdx) : CallInstr (.call x)
  | globalGet (x : GlobalIdx) : CallInstr (.globalGet x)
  | globalSet (x : GlobalIdx) : CallInstr (.globalSet x)
  | block {bt : BlockType} {body : List Instr} (hbt : BlockTypeOK bt)
      (h : ∀ j ∈ body, CallInstr j) : CallInstr (.block bt body)
  | loop {bt : BlockType} {body : List Instr} (hbt : BlockTypeOK bt)
      (h : ∀ j ∈ body, CallInstr j) : CallInstr (.loop bt body)
  | if_ {bt : BlockType} {l r : List Instr} (hbt : BlockTypeOK bt)
      (hl : ∀ j ∈ l, CallInstr j) (hr : ∀ j ∈ r, CallInstr j) : CallInstr (.if_ bt l r)

/-- Numeric locals, a declared type in `ds`, and a `CallInstr` body. -/
def CallFunctionIn (ds : List NumericDecl) (f : Func) : Prop :=
  (∀ t ∈ f.locals, NumVal t) ∧ f.locals.length < 2 ^ 32 ∧
    (∀ i ∈ f.body, CallInstr i) ∧ ∃ ps rs, ds[f.type.toNat]? = some (ps, rs)

/-- `LoopFunctionsExports` with `CallFunctionIn` functions. -/
def CallFunctionsExports (m : Wasm.Module) : Prop :=
  ∃ ds ims ms gs fs es, (∀ d ∈ ds, NumericDeclOK d) ∧
    (∀ im ∈ ims, NumericImportOK ds.length im) ∧ (∀ mt ∈ ms, mt.address = .i32) ∧
    (∀ g ∈ gs, NumConstGlobal g) ∧ (∀ f ∈ fs, CallFunctionIn ds f) ∧
    (∀ e ∈ es, NameOK e.name ∧ ExportKindOK e.index) ∧
    m = typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es

/-- Function, global, local and label indices in scope; defined on `CallInstr` forms only. -/
inductive ScopeOK (nf ng nl : Nat) : Nat → Instr → Prop where
  | num {n : Nat} {i : Instr} (h : NumStraightInstr i) : ScopeOK nf ng nl n i
  | localGet {n : Nat} {x : LocalIdx} (h : x.toNat < nl) : ScopeOK nf ng nl n (.localGet x)
  | localSet {n : Nat} {x : LocalIdx} (h : x.toNat < nl) : ScopeOK nf ng nl n (.localSet x)
  | localTee {n : Nat} {x : LocalIdx} (h : x.toNat < nl) : ScopeOK nf ng nl n (.localTee x)
  | intRelOp {n : Nat} (t : IntType) (op : IntRelOp) : ScopeOK nf ng nl n (.intRelOp t op)
  | br {n : Nat} {l : LabelIdx} (h : l.toNat < n) : ScopeOK nf ng nl n (.br l)
  | brIf {n : Nat} {l : LabelIdx} (h : l.toNat < n) : ScopeOK nf ng nl n (.brIf l)
  | return_ {n : Nat} : ScopeOK nf ng nl n .return_
  | call {n : Nat} {x : FuncIdx} (h : x.toNat < nf) : ScopeOK nf ng nl n (.call x)
  | globalGet {n : Nat} {x : GlobalIdx} (h : x.toNat < ng) : ScopeOK nf ng nl n (.globalGet x)
  | globalSet {n : Nat} {x : GlobalIdx} (h : x.toNat < ng) : ScopeOK nf ng nl n (.globalSet x)
  | block {n : Nat} {bt : BlockType} {body : List Instr}
      (h : ∀ j ∈ body, ScopeOK nf ng nl (n + 1) j) : ScopeOK nf ng nl n (.block bt body)
  | loop {n : Nat} {bt : BlockType} {body : List Instr}
      (h : ∀ j ∈ body, ScopeOK nf ng nl (n + 1) j) : ScopeOK nf ng nl n (.loop bt body)
  | if_ {n : Nat} {bt : BlockType} {l r : List Instr} (hl : ∀ j ∈ l, ScopeOK nf ng nl (n + 1) j)
      (hr : ∀ j ∈ r, ScopeOK nf ng nl (n + 1) j) : ScopeOK nf ng nl n (.if_ bt l r)

/-- A body's indices are in scope, counting the implicit function label. -/
def BodyInScope (nf ng nl : Nat) (body : List Instr) : Prop :=
  ∀ i ∈ body, ScopeOK nf ng nl 1 i

end Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
