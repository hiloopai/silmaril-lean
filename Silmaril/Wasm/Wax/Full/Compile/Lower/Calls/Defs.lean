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

* The elaborator records its decision in the typed tree, and `classifyTyped` reads it
  back, so the lowering needs no module tables and picks the instruction the elaborator
  chose. A callee or table receiver that is a name and not a value carries no cells:
  `f` with no cells is a direct call, `t[i]` whose `t` carries no cells is a table
  access. A value read (`.get` of a local or global) always carries one cell.
* The scalar numeric methods are the numeric lane's (`Lower.Methods`), registered
  before this one. A method call that reaches this lane is a struct-field `call_ref`;
  under `become` a method call is offered to the dispatcher first.
* Arguments come first, then the callee: the table index for `call_indirect`, the
  reference for `call_ref`, nothing for `call`. This is upstream's `Folded` order.
* `become` lowers the call, then turns its last instruction into the `return_call*`
  form (`returnForm?`). An intrinsic has no tail form: its result is returned with
  `return`, as upstream does.
* Hints. Upstream puts a node's hints on the head of its folded node, which is the
  last instruction of a call's flat code; the shared dispatcher does the same
  (`attachHintsLast`). This lane runs upstream's placement check
  (`Validation.check_hints`, `checkCarrier`) on that instruction first. No call hint is
  dropped: every call lowers to a single folded node.
* A function used as a value is elaborated to a `.path ⟨"<func>", _⟩ f` node with its
  reference type (`Elab.Calls.elabFuncRef`); it lowers to `ref.func $f`.
-/

namespace Silmaril.Wasm.Wax.Full.Lower.Calls

open Target Elab Elab.Calls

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

/-- The hint values a Wax node carries, without their source spans. -/
def hintValues (h : Hints) : Option Bool × Option Nat × Option (List (String × Nat)) :=
  (h.branch.map (·.value), h.freq.map (·.value),
    h.targets.map fun t => t.value.map fun (f, p) => (f.desc, p))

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
  if Lower.Hints.isEmpty h then return
  let some last := code.getLast? | throw "a hint on code with no instruction"
  if h.branch.isSome then
    throw "A branch hint may only prefix a conditional branch (if, br_if, or br_on_*)."
  if h.freq.isSome && !freqCarrier last then
    throw "An instruction-frequency hint may only prefix a call or a control instruction."
  if h.targets.isSome && !targetsCarrier last then
    throw "A call-target hint may only prefix an indirect call (call_ref or call_indirect)."

/-- Check where the node's hints will land. The dispatcher attaches them
(`attachHintsLast`, on the last instruction); the lane returns its code unhinted. -/
def hint (h : Hints) (code : List TInstr) : LowerM (List TInstr) := do
  liftE (checkCarrier h code)
  return code

/-- The type use of a `call_indirect`: a named type stays named, an inline signature
stays inline. -/
def namedUse (remap : String → String) (ft : Ident) : TTypeUse := (some (index remap ft), none)
def inlineUse (remap : String → String) (sign : FuncType) : TTypeUse :=
  (none, some (funcType remap sign))

/-- The call instruction for a callee whose operands are already lowered: `none` for
the callees that are not a plain call (intrinsics). -/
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

/-- The callee shape the elaborator chose, read back from the typed tree (see the
module documentation). The type of a table's elements comes from the access node's
annotation. -/
def classifyTyped (t : Typing) (callee : TypedInstr) : Callee Annot :=
  -- A table receiver: a name, so a `.get` without cells.
  let tableOf? : TypedInstr → Option Ident
    | .mk (.get tab) a _ => match a.cells.isEmpty with | true => some tab | false => none
    | _ => none
  match callee.desc with
  | .get f => match callee.info.cells.isEmpty with
    | true => .direct f
    | false => .ref
  | .arrayGet r idx => match tableOf? r, t.valType? callee with
    | some tab, some (.ref ⟨_, .type_ ft⟩) => .tableNamed tab idx ft
    | _, _ => .ref
  | .cast (.mk (.arrayGet r idx) _ _) (.valtype (.ref ⟨n, .type_ ft⟩)) => match tableOf? r with
    | some tab => .tableCast tab idx n ft
    | none => .ref
  | .cast (.mk (.arrayGet r idx) _ _) (.functype n sign) => match tableOf? r with
    | some tab => .tableInline tab idx n sign
    | none => .ref
  | .path ns name => .path ns name
  | _ => .ref

/-- The calls the lowering owns: those `Elab.Calls.ownsCallee` accepted. After
elaboration a `path` callee is one of this lane's `i64::…` intrinsics or an error
already reported, so only that namespace is kept. A method call is this lane's when no
earlier lowering hook claimed it: a `call_ref` through a struct field. -/
def owns {ι : Type} (callee : Instr ι) : Bool :=
  match callee.desc with
  | .path ns _ => ns.desc == "i64"
  | _ => true

section Lower

variable (recur : TypedInstr → LowerM (List TInstr))

/-- A call: the arguments, then the callee's operand, then the call instruction. As
upstream, the callee's operand (table index or reference) is lowered before the
arguments, which fixes the order in which nested `let`s allocate locals. -/
def lowerCall (callee : TypedInstr) (args : List TypedInstr) : LowerM (List TInstr) := do
  let t ← read
  let shape := classifyTyped t callee
  let calleeCode ← match shape with
    | .direct _ | .path _ _ => pure []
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
      hint i.hints (← lowerCall recur f args) else none
  | .path ns f => if ns.desc == funcRefMarker then some (pure [.refFunc (.id f.desc)]) else none
  | .tailCall f args => some do
    let viaDispatcher := match f.desc with | .structGet .. => true | _ => false
    let code ← if owns f && !viaDispatcher then lowerCall recur f args
      -- A call another lane owns, or a method call (which the gc lane's array methods
      -- may own): lowered through the dispatcher from the call's annotation.
      else recur (.mk (.call f args) i.info {})
    hint i.hints (tailOf code)
  | _ => none

/-- The calls lane (`LowerLane`). -/
def lane : LowerLane where
  name := "calls"
  run h i := match lower? h.lowerInstr i with
    | some k => some <$> k
    | none => pure none

end Lower

end Silmaril.Wasm.Wax.Full.Lower.Calls
