module

public import Silmaril.Wasm.Wax.Full.Elab.Body.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Types.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Attributes.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Namespace.Defs

@[expose] public section

/-! # The lane API of the lowering

The lowering of typed bodies is split into the same lanes as the elaborator
(`Elab.Lane`). A lane lives in `Compile/Lower/<Lane>/` and provides a `LowerLane`: given
the shared dispatcher's `LowerHooks`, it lowers the typed instructions it owns to the text
target and declines (`none`) the others. The shared dispatcher (`Lower.Body`) handles
the numeric and locals core and tries the registered lanes in order
(`Lower.Registry`).

Rules for a lane:
* Decline before changing any state.
* Lower sub-instructions through `LowerHooks.lowerInstr` and sequences through
  `LowerHooks.lowerSeq`.
* Use the helpers below for labels (`labelIdx`, `inside`, `freshLoopLabel`), block types
  (`blockTypeOf`), locals (`allocLocal`, `bindName`) and operand types (`operandType`).
* The reference is `instruction` of `src/lib-conversion/to_wasm.ml` at commit
  `a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047`.
-/

namespace Silmaril.Wasm.Wax.Full.Lower

open Target Elab

/-- The lowering state of one function. -/
structure LState where
  ns : Namespace := .make
  /-- Wax local name to its Wasm name, innermost first. -/
  locals : List (String × String) := []
  /-- Allocated locals, most recent first (`allocated_locals`). -/
  allocated : List (Option String × TValType) := []
  /-- `ret.return`: the function body's label and its depth from the current point. A
  branch to it is written as a depth, since the body has no `block`. -/
  retLabel : Option (String × Nat) := none
  /-- `ret.labels`: the enclosing labels, innermost first. -/
  labels : List String := []
  deriving Inhabited

abbrev LowerM := ReaderT Typing (StateT LState (Except String))

def allocLocal (name : String) (t : TValType) : LowerM String :=
  modifyGet fun s =>
    let (w, ns) := s.ns.add name
    (w, { s with ns, allocated := (some w, t) :: s.allocated })

def bindName (name w : String) : LowerM Unit :=
  modify fun s => { s with locals := (name, w) :: s.locals }

/-- `binop`: the instruction for an operator at an operand type. -/
def binop (op : BinOp) (t : ValType) : Except String TInstr :=
  let int (is64 : Bool) (o : IntBinOp) : TInstr := .binOp (if is64 then .i64 o else .i32 o)
  let flt (is64 : Bool) (o : FloatBinOp) : TInstr := .binOp (if is64 then .f64 o else .f32 o)
  let sg : Full.Signage → Target.Signage | .signed => .signed | .unsigned => .unsigned
  match t with
  | .i32 | .i64 =>
    let w := t == .i64
    match op with
    | .add => .ok (int w .add) | .sub => .ok (int w .sub) | .mul => .ok (int w .mul)
    | .div (some s) => .ok (int w (.div (sg s))) | .rem s => .ok (int w (.rem (sg s)))
    | .and => .ok (int w .and) | .or => .ok (int w .or) | .xor => .ok (int w .xor)
    | .shl => .ok (int w .shl) | .shr s => .ok (int w (.shr (sg s)))
    | .eq => .ok (int w .eq) | .ne => .ok (int w .ne)
    | .lt (some s) => .ok (int w (.lt (sg s))) | .gt (some s) => .ok (int w (.gt (sg s)))
    | .le (some s) => .ok (int w (.le (sg s))) | .ge (some s) => .ok (int w (.ge (sg s)))
    | _ => .error "no integer instruction for this operator"
  | .f32 | .f64 =>
    let w := t == .f64
    match op with
    | .add => .ok (flt w .add) | .sub => .ok (flt w .sub) | .mul => .ok (flt w .mul)
    | .div none => .ok (flt w .div) | .eq => .ok (flt w .eq) | .ne => .ok (flt w .ne)
    | .lt none => .ok (flt w .lt) | .gt none => .ok (flt w .gt)
    | .le none => .ok (flt w .le) | .ge none => .ok (flt w .ge)
    | _ => .error "no float instruction for this operator"
  | _ => .error "no numeric instruction at a non-numeric type"

/-- A constant of a numeric type with its literal text. -/
def const (t : ValType) (lit : String) : Except String TInstr :=
  match t with
  | .i32 => .ok (.const (.i32 lit)) | .i64 => .ok (.const (.i64 lit))
  | .f32 => .ok (.const (.f32 lit)) | .f64 => .ok (.const (.f64 lit))
  | _ => .error "a literal at a non-numeric type"

/-- `neg_int_const_fits`: `-n` is representable in `bits` bits. -/
def negFits (bits : Nat) (s : String) : Bool :=
  match Literal.int64? s with
  | some v => v ≤ 2 ^ (bits - 1)
  | none => false

def liftE {α : Type} (e : Except String α) : LowerM α :=
  match e with
  | .ok a => pure a
  | .error m => throw m

/-- The value type of a one-value node, defaulting dead code to `i32` (upstream's
fallback for an operand with no type). -/
def operandType (i : TypedInstr) : LowerM ValType := do
  match (← read).valType? i with
  | some t => pure t
  | none => pure .i32

/-- `label`: a branch target, as a depth for the function body's label. -/
def labelIdx (l : Label) : LowerM TIdx := do
  match (← get).retLabel with
  | some (r, d) => if r == l.desc then pure (.num d) else pure (.id l.desc)
  | none => pure (.id l.desc)

/-- `push`: enter a construct with an optional label. -/
def pushLabel (l : Option String) : LowerM Unit :=
  modify fun s =>
    { s with
      retLabel := match s.retLabel, l with
        | some (r, _), some l' => if r == l' then none else some (r, (s.retLabel.map (·.2)).getD 0 + 1)
        | some (r, d), none => some (r, d + 1)
        | none, _ => none
      labels := match l with | some l => l :: s.labels | none => s.labels }

/-- Run `k` inside a construct: labels and the local scope are restored afterwards
(allocated locals stay). -/
def inside {α : Type} (l : Option String) (k : LowerM α) : LowerM α := do
  let saved ← get
  pushLabel l
  let r ← k
  modify fun s => { s with retLabel := saved.retLabel, labels := saved.labels, locals := saved.locals }
  return r

/-- The block type of a construct: the declared one, else the results the typer
inferred (`blocktype`: none, one value type, or an inline type use). -/
def blockTypeOf (typ : FuncType) (i : TypedInstr) : LowerM (Option (BlockType Spelling.text)) := do
  let t ← read
  if !typ.results.isEmpty then return blockType t.info.remap typ
  let rs := (t.types i.info).toList
  if rs.any (·.isNone) then throw "a block result has no type"
  let rs := rs.filterMap id |>.map Typing.unpack
  -- Omitted results are the inferred ones; parameters are always declared.
  if !typ.params.isEmpty then
    return blockType t.info.remap { typ with results := rs }
  match rs with
  | [] => return none
  | [r] => return some (.valType (valType t.info.remap r))
  | _ => return some (.typeUse (none, some ⟨#[], (rs.map (valType t.info.remap)).toArray⟩))

/-- `labels_in_list`: every label defined in some instructions. -/
partial def labelsIn (is : List TypedInstr) : List String :=
  is.flatMap fun i =>
    let own (l : Option Label) := (l.map (·.desc)).toList
    match i.desc with
    | .block l _ b | .loop l _ b => own l ++ labelsIn b.desc
    | .if_ l _ c t e => own l ++ labelsIn [c] ++ labelsIn t.desc ++ ((e.map (labelsIn ·.desc)).getD [])
    | .while_ l c st b => own l ++ labelsIn [c] ++ labelsIn st.toList ++ labelsIn b.desc
    | .tryTable l _ _ b => own l ++ labelsIn b.desc
    | .sequence is => labelsIn is
    | .binOp _ a b => labelsIn [a, b]
    | .unOp _ a | .cast a _ | .set _ _ a | .tee _ a | .brIf _ a => labelsIn [a]
    | .let_ _ (some a) | .br _ (some a) | .return_ (some a) => labelsIn [a]
    | .select a b c => labelsIn [a, b, c]
    | _ => []

/-- `fresh_loop_label`: `loop`, `loop2`, … avoiding the enclosing labels and `avoid`. -/
def freshLoopLabel (avoid : List String) : LowerM String := do
  let used := (← get).labels ++ avoid
  let rec pick : Nat → Nat → String
    | 0, _ => "loop"
    | n + 1, k => let c := if k == 1 then "loop" else s!"loop{k}"
      if used.contains c then pick n (k + 1) else c
  return pick (used.length + 1) 1

/-- The shared dispatcher, as seen by a lane. -/
structure LowerHooks where
  lowerInstr : TypedInstr → LowerM (List TInstr)
  lowerSeq : List TypedInstr → LowerM (List TInstr)

/-- A lane of the lowering. -/
structure LowerLane where
  name : String
  /-- Lower an owned instruction, or decline with `none` without changing state. -/
  run : LowerHooks → TypedInstr → LowerM (Option (List TInstr))

/-- A lane written against the `lower? typing recur i` signature. -/
def LowerLane.ofRecur (name : String)
    (f : Typing → (TypedInstr → LowerM (List TInstr)) → TypedInstr → LowerM (Option (List TInstr))) :
    LowerLane :=
  ⟨name, fun h i => do f (← read) h.lowerInstr i⟩

end Silmaril.Wasm.Wax.Full.Lower
