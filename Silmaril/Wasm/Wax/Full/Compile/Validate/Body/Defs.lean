module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.Plain.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Target.Walk.Defs

@[expose] public section

/-! # Wax full target validation: instruction sequences and function bodies

The operand-stack checker for bodies that mix Core and extension instructions. It is the
validation algorithm of the WebAssembly specification (appendix "Validation Algorithm"),
written over the target's structured syntax, and upstream ocsigen/wax `v0.3.0`'s
instruction checker (`src/lib-wasm/validation.ml`, commit
`a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047`) follows the same algorithm.

* The operand stack (`St.stk`, top first) holds known value types, `bot` (any type) and
  `botRef` (any reference type). `bot` and `botRef` appear only in unreachable code.
* `St.unr` marks the stack as polymorphic after `unreachable`, `br`, `return`, `throw`…:
  popping past the bottom yields `bot`.
* `St.init` tracks which locals are initialized. A non-defaultable local must be set
  before it is read. Initialization inside a block is forgotten at its `end`.
* Labels are `Ctx.labels`, innermost first, and are extended by each block.

Every instruction goes through one of three paths:

* **Extension instructions** (`InScope`) use the judgement `HasType` of `Validate.Instr`,
  through `instrType?`, with the current labels. `Thms` proves that the stack effect is
  exactly that type (`step_ext`).
* **Ordinary instructions of fixed type** (`plainScope`) use `plainType?`.
* **Stack-dependent and control instructions** (`specialScope`) are checked here:
  - control: blocks, `loop`, `if`, `try_table`, legacy `try`;
  - branches: `br*`, `br_on_null`, `br_on_non_null`, `br_on_cast*`;
  - exits: `return*`, `throw*`, `unreachable`;
  - stack: `drop`, `select`;
  - locals: `local.*`;
  - references: `ref.is_null`, `ref.as_non_null`, `extern.convert_any`,
    `any.convert_extern`, `ref.get_desc`.

`covered i` is the union of the three scopes. `checkBody` first walks the whole body
(`preorderList`). If any instruction is not covered, the verdict is `outOfScope`. Out of
scope is therefore a property of the syntax alone, never a typing error
(`checkBody_outOfScope_iff`). Otherwise the verdict is `ok` or `invalid` with a reason.

**Theorem scope.** `Thms` proves:
- the three-way classification;
- that each extension instruction's stack effect is its `HasType` type;
- that the checker is deterministic.

There is no declarative typing relation for whole sequences with a soundness or
completeness theorem against it yet. The checker is the specification's algorithm, and
its typing of ordinary instructions is not proved equal to the certified Core validator's
(that is T7's bridge).
-/

namespace Silmaril.Wasm.Wax.Full.Validate

open Target

/-- An operand-stack entry. -/
inductive Opd where
  | val (t : BValType)
  /-- Any value type (unreachable code). -/
  | bot
  /-- Any reference type (unreachable code). -/
  | botRef
  deriving Repr, DecidableEq, Inhabited

/-- The checker state within one block. -/
structure St where
  stk : List Opd := []
  unr : Bool := false
  init : Array Bool := #[]
  deriving Repr, DecidableEq, Inhabited

/-- Why a body is rejected or not checked. -/
inductive BodyErr where
  | invalid (msg : String)
  | outOfScope (what : String)
  deriving Repr, DecidableEq, Inhabited

/-- The checker's monad: an error is a typing error, with its reason. Out of scope is
decided before the checker runs (`checkBody`), so the checker itself never reports it. -/
abbrev BM := Except String

def bad {α : Type} (msg : String) : BM α := .error msg

/-- The instructions handled by the stack checker itself. -/
def specialScope : BInstr → Bool
  | .block .. | .loop .. | .if .. | .tryTable .. | .try .. | .unreachable | .nop | .throw _
  | .throwRef | .br _ | .brIf _ | .brTable .. | .brOnNull _ | .brOnNonNull _ | .brOnCast ..
  | .brOnCastFail .. | .return | .returnCall _ | .returnCallRef _ | .returnCallIndirect ..
  | .drop | .select _ | .localGet _ | .localSet _ | .localTee _ | .refIsNull | .refAsNonNull
  | .externConvertAny | .anyConvertExtern | .refGetDesc _ | .refCastDescEq _
  | .brOnCastDescEq .. | .brOnCastDescEqFail .. | .hinted .. => true
  | _ => false

/-- The instructions the body checker covers. -/
def covered (i : BInstr) : Bool := inScope i || plainScope i || specialScope i

namespace St

def push (ts : List BValType) (s : St) : St := { s with stk := ts.reverse.map .val ++ s.stk }

def pushOpd (o : Opd) (s : St) : St := { s with stk := o :: s.stk }

def pop (s : St) : BM (Opd × St) :=
  match s.stk with
  | o :: r => .ok (o, { s with stk := r })
  | [] => if s.unr then .ok (.bot, s) else bad "operand stack underflow"

/-- Pop a reference operand: `none` for an unknown one. -/
def popRef (s : St) : BM (Option (RefType Nat) × St) := do
  let (o, s) ← s.pop
  match o with
  | .bot | .botRef => pure (none, s)
  | .val (.ref r) => pure (some r, s)
  | .val _ => bad "expected a reference operand"

/-- Unreachable from here: drop the stack and make it polymorphic. -/
def kill (s : St) : St := { s with stk := [], unr := true }

end St

namespace Ctx
variable (C : Ctx)

def popT (t : BValType) (s : St) : BM St := do
  let (o, s) ← s.pop
  match o with
  | .bot => pure s
  | .botRef => match t with | .ref _ => pure s | _ => bad "expected a non-reference operand"
  | .val u => if C.sub u t then pure s else bad "type mismatch"

/-- Pop operands of types `ts` (bottom first). -/
def popTs (ts : List BValType) (s : St) : BM St :=
  ts.foldr (fun t acc => acc >>= C.popT t) (pure s)

/-- The end of a block: exactly the results remain. -/
def finish (rs : List BValType) (s : St) : BM Unit := do
  let s ← C.popTs rs s
  if s.stk.isEmpty then pure () else bad "values remain on the stack at the end of a block"

def valOk : BValType → Bool
  | .ref r => C.heapOk r.typ
  | _ => true

def blockSig : Option (BlockType Spelling.binary) → BM Sig
  | none => pure ([], [])
  | some (.valType t) => if C.valOk t then pure ([], [t]) else bad "invalid block type"
  | some (.typeUse x) => match C.funcType? x with
    | some s => pure s
    | none => bad "block type is not a function type"

def label (l : Nat) : BM (List BValType) :=
  match C.labels[l]? with
  | some ts => pure ts
  | none => bad "unknown label"

/-- Split a label type into its prefix and its last (reference) type. -/
def labelLastRef (l : Nat) : BM (List BValType × BValType) := do
  let ts ← C.label l
  match ts.getLast? with
  | some t@(.ref _) => pure (ts.dropLast, t)
  | _ => bad "the label must end in a reference type"

/-- An exception tag: a function type without results. -/
def exnTag (t : Nat) : BM (List BValType) :=
  match C.tagType? t with
  | some (ps, []) => pure ps
  | some _ => bad "an exception tag has no results"
  | none => bad "unknown tag"

def matchLabel (ts : List BValType) (l : Nat) : BM Unit := do
  let L ← C.label l
  if C.subs ts L then pure () else bad "catch clause does not match its label"

def checkCatch : Catch Spelling.binary → BM Unit
  | .catch t l => do C.matchLabel (← C.exnTag t) l
  | .catchRef t l => do C.matchLabel ((← C.exnTag t) ++ [.ref ⟨false, .exn⟩]) l
  | .catchAll l => C.matchLabel [] l
  | .catchAllRef l => C.matchLabel [.ref ⟨false, .exn⟩] l

def apply (sig : Sig) (s : St) : BM St := do
  let s ← C.popTs sig.1 s
  pure (s.push sig.2)

def withLabel (L : List BValType) : Ctx := { C with labels := L :: C.labels }

/-- `rt₁ ∖ rt₂`: the type of a reference of type `rt₁` that failed a cast to `rt₂`. -/
def diff (r₁ r₂ : RefType Nat) : RefType Nat := ⟨r₁.nullable && !r₂.nullable, r₁.typ⟩

/-- The cast `rt₁ → rt₂` is well-formed: both heap types are valid and, as upstream with
custom descriptors on, they share a hierarchy; otherwise `rt₂ <: rt₁`. -/
def castOk (r₁ r₂ : RefType Nat) : Bool :=
  (C.castTop? r₁).isSome && (C.castTop? r₂).isSome &&
    (if C.exactAlloc then C.env.topOf r₁.typ == C.env.topOf r₂.typ
     else C.sub (.ref r₂) (.ref r₁))

/-- The descriptor operand of a `*_desc_eq` cast to heap type `h`: the descriptor of its
defined type, exact exactly when `h` is (`descriptor_operand_type`). -/
def descOperand : HeapType Nat → BM BValType
  | .type x => match C.types[x]? with
    | some { descriptor := some d, .. } => pure (.ref ⟨true, .type d⟩)
    | _ => bad "the cast target has no descriptor"
  | .exact x => match C.types[x]? with
    | some { descriptor := some d, .. } => pure (.ref ⟨true, .exact d⟩)
    | _ => bad "the cast target has no descriptor"
  | _ => bad "a descriptor cast needs a defined target type"

/-- `br_on_cast` after its descriptor operand (if any) is consumed. -/
def brCast (l : Nat) (r₁ r₂ : RefType Nat) (fail : Bool) (s : St) : BM St := do
  unless C.castOk r₁ r₂ do bad "invalid cast types"
  let (L, tl) ← C.labelLastRef l
  let toLabel := if fail then Ctx.diff r₁ r₂ else r₂
  let fallthrough := if fail then r₂ else Ctx.diff r₁ r₂
  unless C.sub (.ref toLabel) tl do bad "the cast does not match the label"
  let s ← C.popT (.ref r₁) s
  pure (((← C.popTs L s).push L).push [.ref fallthrough])

end Ctx

/-- Check a non-structured instruction. -/
def checkFlat (C : Ctx) (s : St) (i : BInstr) : BM St :=
  match i with
  | .unreachable => pure s.kill
  | .nop => pure s
  | .throw t => do let ps ← C.exnTag t; pure (← C.popTs ps s).kill
  | .throwRef => do pure (← C.popT (.ref ⟨true, .exn⟩) s).kill
  | .br l => do let L ← C.label l; pure (← C.popTs L s).kill
  | .brIf l => do
    let L ← C.label l
    let s ← C.popT .i32 s
    pure ((← C.popTs L s).push L)
  | .brTable ls d => do
    let s ← C.popT .i32 s
    let Ld ← C.label d
    for l in ls do
      let L ← C.label l
      if L.length != Ld.length then bad "br_table labels differ in arity"
      let _ ← C.popTs L s
    pure (← C.popTs Ld s).kill
  | .brOnNull l => do
    let L ← C.label l
    let (r, s) ← s.popRef
    let s := (← C.popTs L s).push L
    pure (match r with
      | some r => s.push [.ref ⟨false, r.typ⟩]
      | none => s.pushOpd .botRef)
  | .brOnNonNull l => do
    let (L, tl) ← C.labelLastRef l
    let (r, s) ← s.popRef
    match r with
    | some r => if C.sub (.ref ⟨false, r.typ⟩) tl then pure () else bad "br_on_non_null mismatch"
    | none => pure ()
    pure ((← C.popTs L s).push L)
  | .brOnCast l r₁ r₂ => C.brCast l r₁ r₂ false s
  | .brOnCastFail l r₁ r₂ => C.brCast l r₁ r₂ true s
  | .brOnCastDescEq l r₁ r₂ => do
    let d ← C.descOperand r₂.typ
    C.brCast l r₁ r₂ false (← C.popT d s)
  | .brOnCastDescEqFail l r₁ r₂ => do
    let d ← C.descOperand r₂.typ
    C.brCast l r₁ r₂ true (← C.popT d s)
  | .refCastDescEq r => match C.castTop? r with
    | some t => do
      let d ← C.descOperand r.typ
      let s ← C.popT d s
      let s ← C.popT (.ref ⟨true, t⟩) s
      pure (s.push [.ref r])
    | none => bad "invalid cast type"
  | .return => do pure (← C.popTs C.returns s).kill
  | .returnCall f => match C.funcSig? f with
    | some sig => do
      unless C.subs sig.2 C.returns do bad "return_call results do not match"
      pure (← C.popTs sig.1 s).kill
    | none => bad "unknown function"
  | .returnCallRef t => match C.funcType? t with
    | some sig => do
      unless C.subs sig.2 C.returns do bad "return_call_ref results do not match"
      pure (← C.popTs (sig.1 ++ [refNullTo t]) s).kill
    | none => bad "return_call_ref of a non-function type"
  | .returnCallIndirect tb tu => match C.tables[tb]?, C.funcType? tu with
    | some tt, some sig => do
      unless C.sub (.ref tt.reftype) (.ref ⟨true, .func⟩) do bad "table is not a function table"
      unless C.subs sig.2 C.returns do bad "return_call_indirect results do not match"
      pure (← C.popTs (sig.1 ++ [addrVal tt.limits.addressType]) s).kill
    | _, _ => bad "unknown table or type"
  | .drop => do pure (← s.pop).2
  | .select none => do
    let s ← C.popT .i32 s
    let (o₁, s) ← s.pop
    let (o₂, s) ← s.pop
    match o₁, o₂ with
    | .val t, .val u =>
      if isNumVec t && t == u then pure (s.push [t]) else bad "select operands differ"
    | .val t, .bot | .bot, .val t =>
      if isNumVec t then pure (s.push [t]) else bad "untyped select of a reference"
    | .bot, .bot => pure (s.pushOpd .bot)
    | _, _ => bad "untyped select of a reference"
  | .select (some [t]) => do
    unless C.valOk t do bad "invalid select type"
    let s ← C.popT .i32 s
    let s ← C.popT t s
    let s ← C.popT t s
    pure (s.push [t])
  | .select (some _) => bad "select takes one type"
  | .localGet x => match C.locals[x]? with
    | some t =>
      if defaultable t || s.init[x]?.getD false then pure (s.push [t])
      else bad "read of an uninitialized local"
    | none => bad "unknown local"
  | .localSet x => match C.locals[x]? with
    | some t => do
      let s ← C.popT t s
      pure { s with init := s.init.setIfInBounds x true }
    | none => bad "unknown local"
  | .localTee x => match C.locals[x]? with
    | some t => do
      let s ← C.popT t s
      pure ({ s with init := s.init.setIfInBounds x true }.push [t])
    | none => bad "unknown local"
  | .refIsNull => do let (_, s) ← s.popRef; pure (s.push [.i32])
  | .refAsNonNull => do
    let (r, s) ← s.popRef
    pure (match r with
      | some r => s.push [.ref ⟨false, r.typ⟩]
      | none => s.pushOpd .botRef)
  | .externConvertAny => do
    let (r, s) ← s.popRef
    match r with
    | some r =>
      if C.sub (.ref r) (.ref ⟨true, .any⟩) then pure (s.push [.ref ⟨r.nullable, .extern⟩])
      else bad "extern.convert_any of a non-any reference"
    | none => pure (s.push [.ref ⟨false, .extern⟩])
  | .anyConvertExtern => do
    let (r, s) ← s.popRef
    match r with
    | some r =>
      if C.sub (.ref r) (.ref ⟨true, .extern⟩) then pure (s.push [.ref ⟨r.nullable, .any⟩])
      else bad "any.convert_extern of a non-extern reference"
    | none => pure (s.push [.ref ⟨false, .any⟩])
  | .refGetDesc x => match C.types[x]? with
    | some { typ := .struct _, descriptor := some d, .. } => do
      let (r, s) ← s.popRef
      let exact ← match r with
        | some r =>
          if C.sub (.ref r) (refNullTo x) then pure (C.sub (.ref r) (.ref ⟨true, .exact x⟩))
          else bad "ref.get_desc operand mismatch"
        | none => pure true
      pure (s.push [.ref ⟨false, if exact then .exact d else .type d⟩])
    | _ => bad "ref.get_desc of a type without a descriptor"
  | i =>
    if inScope i then
      match instrType? C i with
      | some sig => C.apply sig s
      | none => bad "invalid extension instruction"
    else if plainScope i then
      match plainType? C i with
      | some sig => C.apply sig s
      | none => bad "invalid instruction"
    else bad "instruction not covered (unreachable after the scope pre-pass)"

mutual

/-- Check one instruction. -/
def checkInstr (C : Ctx) (s : St) : BInstr → BM St
  | .block _ bt body => do
    let (ps, rs) ← C.blockSig bt
    let s ← C.popTs ps s
    let inner ← checkSeq (C.withLabel rs) { stk := ps.reverse.map .val, init := s.init } body
    C.finish rs inner
    pure (s.push rs)
  | .loop _ bt body => do
    let (ps, rs) ← C.blockSig bt
    let s ← C.popTs ps s
    let inner ← checkSeq (C.withLabel ps) { stk := ps.reverse.map .val, init := s.init } body
    C.finish rs inner
    pure (s.push rs)
  | .if _ bt t e => do
    let (ps, rs) ← C.blockSig bt
    let s ← C.popT .i32 s
    let s ← C.popTs ps s
    let st ← checkSeq (C.withLabel rs) { stk := ps.reverse.map .val, init := s.init } t
    C.finish rs st
    let se ← checkSeq (C.withLabel rs) { stk := ps.reverse.map .val, init := s.init } e
    C.finish rs se
    pure (s.push rs)
  | .tryTable _ bt cs body => do
    let (ps, rs) ← C.blockSig bt
    cs.forM C.checkCatch
    let s ← C.popTs ps s
    let inner ← checkSeq (C.withLabel rs) { stk := ps.reverse.map .val, init := s.init } body
    C.finish rs inner
    pure (s.push rs)
  | .try _ bt body cs ca => do
    let (ps, rs) ← C.blockSig bt
    let s ← C.popTs ps s
    let inner ← checkSeq (C.withLabel rs) { stk := ps.reverse.map .val, init := s.init } body
    C.finish rs inner
    checkCatches C rs s.init cs
    match ca with
    | some h => do
      let sh ← checkSeq (C.withLabel rs) { init := s.init } h
      C.finish rs sh
    | none => pure ()
    pure (s.push rs)
  | .hinted _ j => checkInstr C s j
  | i => checkFlat C s i

def checkSeq (C : Ctx) (s : St) : List BInstr → BM St
  | [] => pure s
  | i :: is => do checkSeq C (← checkInstr C s i) is

/-- Legacy `catch` handlers: each starts with the tag's parameters. -/
def checkCatches (C : Ctx) (rs : List BValType) (init : Array Bool) :
    List (Nat × List BInstr) → BM Unit
  | [] => pure ()
  | (t, h) :: cs => do
    let ps ← C.exnTag t
    let sh ← checkSeq (C.withLabel rs) { stk := ps.reverse.map .val, init := init } h
    C.finish rs sh
    checkCatches C rs init cs

end

/-- The first instruction of a body, in pre-order, that the checker does not cover. -/
def uncovered? (body : List BInstr) : Option BInstr := (preorderList body).find? (!covered ·)

/-- Check a function body. `C.locals` holds the parameters (the first `nParams`) and
then the declared locals; `C.returns` is the result type. -/
def checkBody (C : Ctx) (nParams : Nat) (body : List BInstr) : Except BodyErr Unit :=
  match uncovered? body with
  | some _ => .error (.outOfScope "the body uses an instruction the checker does not cover")
  | none =>
    let C' := { C with labels := [C.returns] }
    let run : BM Unit := do
      let s ← checkSeq C' { init := Array.ofFn (n := C.locals.size) (·.1 < nParams) } body
      C'.finish C.returns s
    match run with
    | .ok () => .ok ()
    | .error e => .error (.invalid e)

/-- Check a constant-free expression of result type `rs` (no locals, no labels besides the
expression's own). -/
def checkExpr (C : Ctx) (rs : List BValType) (e : List BInstr) : Except BodyErr Unit :=
  checkBody { C with locals := #[], returns := rs } 0 e

end Silmaril.Wasm.Wax.Full.Validate
