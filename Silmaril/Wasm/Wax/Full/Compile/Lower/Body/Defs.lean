module

public import Silmaril.Wasm.Wax.Full.Compile.Lower.Lane.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Attributes.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Depth.Defs

@[expose] public section

/-! # Lowering typed bodies: the shared dispatcher

`instruction` of `src/lib-conversion/to_wasm.ml` in
[ocsigen/wax](https://github.com/ocsigen/wax/blob/a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047/src/lib-conversion/to_wasm.ml)
(commit `a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047`) for the numeric and locals core,
plus the function field (`Func` in `module_`). Every other instruction goes to the
registered lanes (`Lower.Lane`, `Lower.Registry`). The output is the text instance's
flat instruction list. Upstream's `Folded` wrapper is only a WAT layout device, so
operands come first and the operator last.

* A literal becomes a constant of its typed width, with its text kept. `-literal` becomes
  one negative constant when the negation fits (`neg_int_const_fits`). Otherwise `-e` on
  an integer is `0 - e`.
* `binop` picks the instruction from the left operand's type. With no type (dead code)
  it falls back to `i32`, as upstream does.
* `!e` is `eqz` on an integer and `ref.is_null` on a reference.
* Conversions follow `default_cast`'s numeric table, including the
  `(i64 as i32) as i64_s` → `i64.extend32_s` fusion.
* Locals are allocated by a per-function `Namespace`, in upstream's order.
* A `char` becomes `i32.const` with its code point. Upstream keeps a WAT-only `Char`
  node instead; the binary is the same.

The dispatcher is a total function of explicit fuel (`lowerAt`, `dispatchFuel`): each step
(`lowerDescWith`) takes the recursion as a parameter, and the numeric tables (`castInstr`,
`negCode`, `notCode`, with `binop` and `const` in `Lower.Lane`) are separate definitions, so
properties of the lowering can be proved by induction on the fuel.

The fuel is not a cap on the input. When `lowerAt` runs out of fuel on an instruction `i`, it
continues with the budget `lowerDepth i` computed from `i` itself (`lowerFuel`). For the
registered lanes that budget always suffices, so the result does not depend on the fuel at
all: `Lower.Total.lowerAt_eq_lowerWith`.
-/

namespace Silmaril.Wasm.Wax.Full.Lower

open Target Elab

/-- The text form of an instruction's hints. -/
def lowerHints (remap : String → String) (h : Hints) : Target.Hints TIdx where
  branch := h.branch.map (·.value)
  freq := h.freq.map (·.value)
  targets := h.targets.map fun t => t.value.map fun (f, p) => (index remap f, p)

def Hints.isEmpty (h : Hints) : Bool := h.branch.isNone && h.freq.isNone && h.targets.isNone

/-- Attach a Wax instruction's hints to the last instruction it lowered to: the head of
upstream's folded node, where `to_wasm` puts them. -/
def attachHintsLast (remap : String → String) (h : Hints) (code : List TInstr) :
    Except String (List TInstr) :=
  if Hints.isEmpty h then .ok code
  else match code.reverse with
    | last :: rest => .ok ((Instr.hinted (lowerHints remap h) last :: rest).reverse)
    | [] => .error "a hint on an instruction that lowers to nothing"

/-- The initial fuel of the dispatchers. The dispatchers are total functions of their fuel
(`lowerAt`, `Elab.elabAt`), so that they can be reasoned about. For the lowering this is not a
bound on nesting depth: `lowerAt` falls back to an input-derived budget when it runs out
(`lowerFuel`, `lowerDepth`), and with the registered lanes its result is the same at every
fuel (`Lower.Total.lowerAt_eq_lowerWith`). -/
def dispatchFuel : Nat := 100000

/-- The hooks a lane receives, from the dispatcher's recursion `rec`. -/
def lowerHooksOf (rec : TypedInstr → LowerM (List TInstr)) : LowerHooks :=
  ⟨rec, fun is => do return (← is.mapM rec).flatten⟩

/-- `-e` on a numeric value, given the code of `e`: one negative constant is handled by the
dispatcher; otherwise `0 - e` on an integer, `neg` on a float. -/
def negCode (ty : ValType) (ca : List TInstr) : Except String (List TInstr) :=
  match ty with
  | .i32 => .ok ([.const (.i32 "0")] ++ ca ++ [.binOp (.i32 .sub)])
  | .i64 => .ok ([.const (.i64 "0")] ++ ca ++ [.binOp (.i64 .sub)])
  | .f32 => .ok (ca ++ [.unOp (.f32 .neg)])
  | .f64 => .ok (ca ++ [.unOp (.f64 .neg)])
  | _ => .error "`-` on a non-numeric value"

/-- `!e`, given the code of `e`: `eqz` on an integer, `ref.is_null` on a reference. -/
def notCode (ty : ValType) (ca : List TInstr) : Except String (List TInstr) :=
  match ty with
  | .i32 => .ok (ca ++ [.unOp (.i32 .eqz)])
  | .i64 => .ok (ca ++ [.unOp (.i64 .eqz)])
  | .ref _ => .ok (ca ++ [.refIsNull])
  | _ => .error "`!` on a non-integer, non-reference value"

/-- `default_cast`, numeric part: the conversion instruction from the operand's type `inTy`
to the result type `res`; `none` for the identity. -/
def castInstr (typ : CastType) (inTy res : ValType) : Except String (Option TInstr) :=
  let sg : Full.Signage → Target.Signage | .signed => .signed | .unsigned => .unsigned
  let fk : ValType → Option FloatKind | .f32 => some .f32 | .f64 => some .f64 | _ => none
  let ik : ValType → Option IntKind | .i32 => some .i32 | .i64 => some .i64 | _ => none
  match typ with
  | .signedtype n s strict =>
    match inTy, n with
    | .i32, .i64 => .ok (some (.i64ExtendI32 (sg s)))
    | src, .i32 | src, .i64 =>
      match fk src with
      | some f =>
        let op : IntUnOp := if strict then .trunc f (sg s) else .truncSat f (sg s)
        .ok (some (.unOp (if n == .i32 then .i32 op else .i64 op)))
      | none => .error "no conversion for this signed cast"
    | src, .f32 | src, .f64 =>
      match ik src with
      | some k =>
        let op : FloatUnOp := .convert k (sg s)
        .ok (some (.unOp (if n == .f32 then .f32 op else .f64 op)))
      | none => .error "no conversion for this signed cast"
  | _ =>
    match inTy, res with
    | .i64, .i32 => .ok (some .i32WrapI64)
    | .f64, .f32 => .ok (some .f32DemoteF64)
    | .f32, .f64 => .ok (some .f64PromoteF32)
    | a, b => if a == b then .ok none else .error "no conversion for this cast"

/-- `default_cast` of `i` (`v as typ`), given the recursion `rec`. -/
def defaultCastWith (rec : TypedInstr → LowerM (List TInstr)) (i v : TypedInstr)
    (typ : CastType) : LowerM (List TInstr) := do
  let t ← read
  let code ← rec v
  match t.valType? i, t.valType? v with
  | none, _ | _, none => return code
  | some res, some inTy => return code ++ (← liftE (castInstr typ inTy res)).toList

/-- One step of the dispatcher: lower `i`, with every recursive lowering (of operands, and in
the lanes' hooks) done by `rec`. Hints are attached by `lowerAt`. -/
def lowerDescWith (lanes : List LowerLane) (rec : TypedInstr → LowerM (List TInstr))
    (i : TypedInstr) : LowerM (List TInstr) := do
  let hooks := lowerHooksOf rec
  let t ← read
  match i.desc with
  | .int s | .float s => return [← liftE (const (← operandType i) s)]
  | .char c => return [.const (.i32 (toString c.toNat))]
  | .nop => return [.nop]
  -- A hole's value is already on the stack.
  | .hole => return []
  | .binOp op a b => do
    -- `==`/`!=` on references is `ref.eq` (the gc lane's).
    if let some (.ref _) := t.valType? a then
      for l in lanes do
        if let some r ← l.run hooks i then return r
    let ca ← rec a
    let cb ← rec b
    let ty ← operandType a
    return ca ++ cb ++ [← liftE (binop op.desc ty)]
  | .unOp op a => do
    let ty ← operandType a
    match op.desc, a.desc with
    | .neg, .int n | .neg, .float n =>
      let fits := match ty with | .i32 => negFits 32 n | .i64 => negFits 64 n | _ => true
      if fits then return [← liftE (const ty ("-" ++ n))]
      else liftE (negCode ty (← rec a))
    | .neg, _ => liftE (negCode ty (← rec a))
    | .pos, _ => rec a
    | .not, _ => liftE (notCode ty (← rec a))
  | .get x =>
    match (← get).locals.lookup x.desc with
    | some w => return [.localGet (.id w)]
    | none =>
      -- A function used as a value (`ref.func`) is the calls/gc lanes'; a global otherwise.
      for l in lanes do
        if let some r ← l.run hooks i then return r
      return [.globalGet (index t.info.remap x)]
  | .set x op v => do
    let cv ← rec v
    let (store, load) : TInstr × TInstr := match (← get).locals.lookup x.desc with
      | some w => (.localSet (.id w), .localGet (.id w))
      | none => (.globalSet (index t.info.remap x), .globalGet (index t.info.remap x))
    match op with
    | none => return cv ++ [store]
    | some o => return [load] ++ cv ++ [← liftE (binop o.desc (← operandType v)), store]
  | .tee x v => do
    let cv ← rec v
    match (← get).locals.lookup x.desc with
    | some w => return cv ++ [.localTee (.id w)]
    | none => throw "tee of a non-local"
  | .let_ pats none => do
    for (n, ty) in pats.reverse do
      match n, ty with
      | some n, some ty => do
        let w ← allocLocal n.desc (valType t.info.remap ty)
        bindName n.desc w
      | _, _ => pure ()
    return []
  | .let_ [(n, ty)] (some v) => do
    let ty := ty.getD .i32
    match n with
    | some n =>
      let w ← allocLocal n.desc (valType t.info.remap ty)
      let cv ← rec v
      bindName n.desc w
      return cv ++ [.localSet (.id w)]
    | none => return (← rec v) ++ [.drop]
  | .let_ pats (some v) => do
    let cv ← rec v
    let mut stores := []
    for (n, ty) in pats.reverse do
      match n with
      | some n =>
        let w ← allocLocal n.desc (valType t.info.remap (ty.getD .i32))
        bindName n.desc w
        stores := stores ++ [(Instr.localSet (.id w) : TInstr)]
      | none => stores := stores ++ [(Instr.drop : TInstr)]
    return cv ++ stores
  | .cast v (.ascribed _) => rec v
  | .cast v typ => do
    -- A lane may own the conversion (the memory lane's fused narrow loads, the gc lane's
    -- reference casts); otherwise the numeric table below applies.
    for l in lanes do
      if let some r ← l.run hooks i then return r
    -- `(e as i32) as i64_s` with `e : i64` is `i64.extend32_s` (no other spelling).
    match v.desc, typ with
    | .cast inner (.valtype .i32), .signedtype .i64 .signed _ =>
      if t.valType? inner == some .i64 then
        return (← rec inner) ++ [.unOp (.i64 (.extendS .w32))]
      else defaultCastWith rec i v typ
    | _, _ => defaultCastWith rec i v typ
  | .sequence is => return (← is.mapM (rec)).flatten
  -- A statement-level `#[if]` left open: upstream's text `If_annotation`, printed as
  -- `(@if …)` in Wax WAT and refused by plain WAT and the binary resolver.
  -- With owner scopes, each side is lowered with its owner run's `remap`
  -- (`TypeInfo.sideRemap`): a synthesized type there is the one that run sees.
  | .ifAnnotation c th el => do
    let ty ← read
    let under (side : Bool) (k : LowerM (List TInstr)) : LowerM (List TInstr) :=
      match ty.info.sideRemap i.info.loc side with
      | some r => withReader (fun t => { t with info := { t.info with remap := r } }) k
      | none => k
    let t ← under true do return (← th.desc.mapM rec).flatten
    let e ← el.mapM fun b => under false do return (← b.desc.mapM rec).flatten
    return [.ifAnnotation (Lower.cond c) t e]
  | _ => do
    for l in lanes do
      if let some r ← l.run hooks i then return r
    throw "not lowered yet: no registered lane owns this instruction"

/-- The dispatcher with a fuel bound on nesting: lower `i`, then attach its hints
(`attachHintsLast`). It fails when nesting exceeds the fuel. `lowerAt` runs it with the budget
`lowerDepth i`, which the registered lanes never exceed (`Lower.Total.lowerFuel_stable`). -/
def lowerFuel (lanes : List LowerLane) : Nat → TypedInstr → LowerM (List TInstr)
  | 0, _ => throw "lowering: instructions nested too deeply"
  | n + 1, i => do
    let code ← lowerDescWith lanes (lowerFuel lanes n) i
    liftE (attachHintsLast (← read).info.remap i.hints code)

/-- The dispatcher with explicit fuel: lower `i`, then attach its hints (`attachHintsLast`).
Lanes return their code without the instruction's own hints; the dispatcher places them once.
When the fuel runs out, the rest of the instruction is lowered with the budget computed from
it (`lowerFuel` at `lowerDepth i`) rather than failing, so the fuel never caps the input. -/
def lowerAt (lanes : List LowerLane) : Nat → TypedInstr → LowerM (List TInstr)
  | 0, i => lowerFuel lanes (lowerDepth i) i
  | n + 1, i => do
    let code ← lowerDescWith lanes (lowerAt lanes n) i
    liftE (attachHintsLast (← read).info.remap i.hints code)

/-- Lower one instruction (`lowerAt` with `dispatchFuel`). With the registered lanes this is
`lowerAt` at every fuel (`Lower.Total.lowerAt_eq_lowerWith`): `dispatchFuel` is not a cap. -/
def lowerWith (lanes : List LowerLane) (i : TypedInstr) : LowerM (List TInstr) :=
  lowerAt lanes dispatchFuel i

/-- One dispatcher step on `i`, recursing with `lowerWith`. -/
def lowerDesc (lanes : List LowerLane) (i : TypedInstr) : LowerM (List TInstr) :=
  lowerDescWith lanes (lowerWith lanes) i

/-- `Func` of `module_`: name the parameters, lower the body, declare the allocated
locals in allocation order. -/
def lowerFuncWith (lanes : List LowerLane) (t : Typing) (name : Ident) (typ : Option Ident) (sign : Option FuncType)
    (body : List TypedInstr) (attrs : List Attribute) (label : Option Label := none) :
    Except String Text.ModuleField := do
  let params := (sign.map (·.params)).getD []
  let st0 : LState := params.foldl (fun s p => match p.desc.1 with
    | some id => let (w, ns) := s.ns.add id.desc; { s with ns, locals := (id.desc, w) :: s.locals }
    | none => s) { retLabel := label.map (·.desc, 0), labels := (label.map (·.desc)).toList }
  let (code, st) ← ((body.mapM (lowerWith lanes)).run t).run st0
  let tu : TTypeUse := (typ.map (index t.info.remap), sign.map (funcType t.info.remap))
  return .func (some name.desc) tu st.allocated.reverse code.flatten
    (← exports name.desc attrs) (compilationPriority attrs)


end Silmaril.Wasm.Wax.Full.Lower
