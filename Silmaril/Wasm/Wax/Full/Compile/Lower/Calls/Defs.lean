module

public import Silmaril.Wasm.Wax.Full.Elab.Calls.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Body.Defs

@[expose] public section

/-! # Lowering calls: the calls lane

The `Call` and `TailCall` arms of `instruction` in `src/lib-conversion/to_wasm.ml` of
[ocsigen/wax](https://github.com/ocsigen/wax/blob/a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047/src/lib-conversion/to_wasm.ml)
(commit `a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047`), for the callees the elaborator
handles (`Elab.Calls`), the `Get` arm for a function used as a value (`ref.func`), and
the hint transfer of `instruction`.

* The callee is classified by `Elab.Calls.classify`, with the lowering's own scope
  (`LState.locals`), so the elaborator and the lowering pick the same instruction.
* Arguments come first, then the callee: the table index for `call_indirect`, the
  reference for `call_ref`, nothing for `call`. This is upstream's `Folded` order.
* `become` lowers the call, then turns its last instruction into the `return_call*`
  form (`returnForm?`). An intrinsic has no tail form: its result is returned with
  `return`, as upstream does.
* Hints. Upstream puts a node's hints on the head of its folded node, which is the
  last instruction of a call's flat code. `withHints` does the same, after
  `checkCarrier` has run upstream's placement check (`Validation.check_hints`) on that
  instruction. No call hint is dropped: every call lowers to a single folded node.
-/

namespace Silmaril.Wasm.Wax.Full.Lower.Calls

open Target Elab Elab.Calls

/-- What the calls lane's lowering reads of the module: function names and tables
(upstream's `ctx.functions` and `ctx.tables`). -/
structure Env where
  functions : List String := []
  tables : List (String × RefType) := []
  deriving Inhabited

/-- The lowering-time scope for `classify`. -/
def scope (env : Env) (locals : List (String × String)) : Scope where
  isLocal x := (locals.lookup x).isSome
  isFunc x := env.functions.contains x
  table? x := env.tables.lookup x

/-- A call instruction's `return_call*` form; `none` for anything else. -/
def returnForm? : TInstr → Option TInstr
  | .call f => some (.returnCall f)
  | .callIndirect t tu => some (.returnCallIndirect t tu)
  | .callRef t => some (.returnCallRef t)
  | _ => none

/-- The inverse of `returnForm?`. -/
def callForm? : TInstr → Option TInstr
  | .returnCall f => some (.call f)
  | .returnCallIndirect t tu => some (.callIndirect t tu)
  | .returnCallRef t => some (.callRef t)
  | _ => none

/-- `Hints.map_targets index`: the hint values, call targets as function indices. -/
def lowerHints (remap : String → String) (h : Hints) : Target.Hints TIdx where
  branch := h.branch.map (·.value)
  freq := h.freq.map (·.value)
  targets := h.targets.map fun t => t.value.map fun (f, p) => (index remap f, p)

def Hints.isEmpty (h : Hints) : Bool :=
  h.branch.isNone && h.freq.isNone && h.targets.isNone

/-- The hint values a Wax node carries, without their source spans. -/
def Hints.values (h : Hints) : Option Bool × Option Nat × Option (List (String × Nat)) :=
  (h.branch.map (·.value), h.freq.map (·.value),
    h.targets.map fun t => t.value.map fun (f, p) => (f.desc, p))

/-- Drop the `hinted` wrappers of an instruction (not those nested in a block body):
hints are advisory and leave the code unchanged. -/
def unhint : TInstr → TInstr
  | .hinted _ i => unhint i
  | i => i

/-- Put a node's hints on its last instruction, the head of its folded node. -/
def withHints (remap : String → String) (h : Hints) (code : List TInstr) : List TInstr :=
  if Hints.isEmpty h then code
  else match code.getLast? with
    | some last => code.dropLast ++ [.hinted (lowerHints remap h) last]
    | none => code

/-- Whether an instruction carries a frequency hint (`Validation.is_instr_freq_target`;
`if` and the conditional branches qualify too, but a call never lowers to them). -/
def freqCarrier : TInstr → Bool
  | .call _ | .callRef _ | .callIndirect _ _ | .returnCall _ | .returnCallRef _
  | .returnCallIndirect _ _ | .block .. | .loop .. | .if .. | .tryTable .. | .try .. => true
  | _ => false

/-- Whether an instruction carries a call-target hint (`is_call_targets_target`). -/
def targetsCarrier : TInstr → Bool
  | .callRef _ | .callIndirect _ _ | .returnCallRef _ | .returnCallIndirect _ _ => true
  | _ => false

/-- The placement check of `Validation.check_hints` for the instruction a call's hints
land on. Upstream runs it on the lowered module (`wax` validates its output), so a
hint that lands on an intrinsic (`i64.add128`) or on the `return` of
`become` on an intrinsic is rejected, not dropped. -/
def checkCarrier (h : Hints) (code : List TInstr) : Except String Unit := do
  if Hints.isEmpty h then return
  let some last := code.getLast? | throw "a hint on code with no instruction"
  if h.branch.isSome then
    throw "A branch hint may only prefix a conditional branch (if, br_if, or br_on_*)."
  if h.freq.isSome && !freqCarrier last then
    throw "An instruction-frequency hint may only prefix a call or a control instruction."
  if h.targets.isSome && !targetsCarrier last then
    throw "A call-target hint may only prefix an indirect call (call_ref or call_indirect)."

/-- Check the carrier, then attach the hints. -/
def hint (remap : String → String) (h : Hints) (code : List TInstr) : LowerM (List TInstr) := do
  liftE (checkCarrier h code)
  return withHints remap h code

/-- The type use of a `call_indirect`: a named type stays named, an inline signature
stays inline. -/
def namedUse (remap : String → String) (ft : Ident) : TTypeUse := (some (index remap ft), none)
def inlineUse (remap : String → String) (sign : FuncType) : TTypeUse :=
  (none, some (funcType remap sign))

/-- The call instruction for a callee whose operands are already lowered: `none` for
the callees that are not a plain call (intrinsics, methods). -/
def callOp {ι : Type} (remap : String → String) (refType : Option ValType) :
    Callee ι → Except String TInstr
  | .direct f => .ok (.call (index remap f))
  | .tableNamed tab _ ft | .tableCast tab _ _ ft => .ok (.callIndirect (index remap tab) (namedUse remap ft))
  | .tableInline tab _ _ sign => .ok (.callIndirect (index remap tab) (inlineUse remap sign))
  | .ref => match refType with
    | some (.ref ⟨_, .type_ ft⟩) | some (.ref ⟨_, .exact ft⟩) => .ok (.callRef (index remap ft))
    | _ => .error "call_ref on a callee that is not a typed function reference"
  | .path ns n => match ns.desc, n.desc with
    | "i64", "add128" => .ok .add128
    | "i64", "sub128" => .ok .sub128
    | "i64", "mul_wide_s" => .ok (.mulWide .signed)
    | "i64", "mul_wide_u" => .ok (.mulWide .unsigned)
    | a, b => .error s!"not lowered yet: intrinsic `{a}::{b}`"
  | .method _ _ => .error "not lowered yet: method calls belong to the memory and gc lanes"

/-- The calls the lowering owns: those `Elab.Calls.ownsCallee` accepted. After
elaboration a `path` callee is one of this lane's `i64::…` intrinsics or an error
already reported, so only that namespace is kept. -/
def owns {ι : Type} (callee : Instr ι) : Bool :=
  match callee.desc with
  | .structGet .. => false
  | .path ns _ => ns.desc == "i64"
  | _ => true

section Lower

variable (env : Env) (recur : TypedInstr → LowerM (List TInstr))

/-- A call: the arguments, then the callee's operand, then the call instruction. As
upstream, the callee's operand (table index or reference) is lowered before the
arguments, which fixes the order in which nested `let`s allocate locals. -/
def lowerCall (callee : TypedInstr) (args : List TypedInstr) : LowerM (List TInstr) := do
  let t ← read
  let shape := classify (scope env (← get).locals) callee
  let calleeCode ← match shape with
    | .direct _ | .path _ _ | .method _ _ => pure []
    | .tableNamed _ idx _ | .tableCast _ idx _ _ | .tableInline _ idx _ _ => recur idx
    | .ref => recur callee
  let argCode := (← args.mapM recur).flatten
  let op ← liftE (callOp t.info.remap (t.valType? callee) shape)
  return argCode ++ calleeCode ++ [op]

/-- The tail form of a lowered call: the last instruction becomes `return_call*`, or,
for an intrinsic, a `return` follows. -/
def tailOf (code : List TInstr) : List TInstr :=
  match code.getLast? >>= returnForm? with
  | some r => code.dropLast ++ [r]
  | none => code ++ [.return]

/-- The calls lane's lowering entry, with the node's hints applied: every tail call,
and the calls this lane owns (`owns`). Any other instruction is not this lane's
(`none`). -/
def lower? (i : TypedInstr) : Option (LowerM (List TInstr)) :=
  match i.desc with
  | .call f args => if owns f then some do
      hint (← read).info.remap i.hints (← lowerCall env recur f args) else none
  | .tailCall f args => some do
    let code ← if owns f then lowerCall env recur f args
      -- A call another lane owns: lowered by that lane from the call's annotation.
      else recur (.mk (.call f args) i.info {})
    hint (← read).info.remap i.hints (tailOf code)
  | _ => none

/-- A name read as a value that denotes a function, not shadowed by a local: the
`ref.func` of the `Get` arm. `none` for a local or a global. -/
def funcRef? (remap : String → String) (locals : List (String × String)) (x : Ident) :
    Option TInstr :=
  if env.functions.contains x.desc && (locals.lookup x.desc).isNone then
    some (.refFunc (index remap x))
  else none

end Lower

end Silmaril.Wasm.Wax.Full.Lower.Calls
