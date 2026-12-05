module

public import Silmaril.Wasm.Wax.Full.Compile.Lower.Lane.Defs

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

mutual

/-- Lower one instruction, then attach its hints (`attachHintsLast`). Lanes return their
code without the instruction's own hints; the dispatcher places them once. -/
partial def lowerWith (lanes : List LowerLane) (i : TypedInstr) : LowerM (List TInstr) := do
  let code ← lowerDesc lanes i
  liftE (attachHintsLast (← read).info.remap i.hints code)

partial def lowerDesc (lanes : List LowerLane) (i : TypedInstr) : LowerM (List TInstr) := do
  let hooks : LowerHooks := ⟨lowerWith lanes, fun is => do return (← is.mapM (lowerWith lanes)).flatten⟩
  let t ← read
  match i.desc with
  | .int s | .float s => return [← liftE (const (← operandType i) s)]
  | .char c => return [.const (.i32 (toString c.toNat))]
  | .nop => return [.nop]
  | .binOp op a b => do
    -- `==`/`!=` on references is `ref.eq` (the gc lane's).
    if let some (.ref _) := t.valType? a then
      for l in lanes do
        if let some r ← l.run hooks i then return r
    let ca ← lowerWith lanes a
    let cb ← lowerWith lanes b
    let ty ← operandType a
    return ca ++ cb ++ [← liftE (binop op.desc ty)]
  | .unOp op a => do
    let ty ← operandType a
    match op.desc, a.desc with
    | .neg, .int n | .neg, .float n =>
      let fits := match ty with | .i32 => negFits 32 n | .i64 => negFits 64 n | _ => true
      if fits then return [← liftE (const ty ("-" ++ n))]
      else negGeneral ty (← lowerWith lanes a)
    | .neg, _ => negGeneral ty (← lowerWith lanes a)
    | .pos, _ => lowerWith lanes a
    | .not, _ =>
      let ca ← lowerWith lanes a
      match ty with
      | .i32 => return ca ++ [.unOp (.i32 .eqz)]
      | .i64 => return ca ++ [.unOp (.i64 .eqz)]
      | .ref _ => return ca ++ [.refIsNull]
      | _ => throw "`!` on a non-integer, non-reference value"
  | .get x =>
    match (← get).locals.lookup x.desc with
    | some w => return [.localGet (.id w)]
    | none =>
      -- A function used as a value (`ref.func`) is the calls/gc lanes'; a global otherwise.
      for l in lanes do
        if let some r ← l.run hooks i then return r
      return [.globalGet (index t.info.remap x)]
  | .set x op v => do
    let cv ← lowerWith lanes v
    let (store, load) : TInstr × TInstr := match (← get).locals.lookup x.desc with
      | some w => (.localSet (.id w), .localGet (.id w))
      | none => (.globalSet (index t.info.remap x), .globalGet (index t.info.remap x))
    match op with
    | none => return cv ++ [store]
    | some o => return [load] ++ cv ++ [← liftE (binop o.desc (← operandType v)), store]
  | .tee x v => do
    let cv ← lowerWith lanes v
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
      let cv ← lowerWith lanes v
      bindName n.desc w
      return cv ++ [.localSet (.id w)]
    | none => return (← lowerWith lanes v) ++ [.drop]
  | .let_ pats (some v) => do
    let cv ← lowerWith lanes v
    let mut stores := []
    for (n, ty) in pats.reverse do
      match n with
      | some n =>
        let w ← allocLocal n.desc (valType t.info.remap (ty.getD .i32))
        bindName n.desc w
        stores := stores ++ [(Instr.localSet (.id w) : TInstr)]
      | none => stores := stores ++ [(Instr.drop : TInstr)]
    return cv ++ stores
  | .cast v (.ascribed _) => lowerWith lanes v
  | .cast v typ => do
    -- A lane may own the conversion (the memory lane's fused narrow loads, the gc lane's
    -- reference casts); otherwise the numeric table below applies.
    for l in lanes do
      if let some r ← l.run hooks i then return r
    -- `(e as i32) as i64_s` with `e : i64` is `i64.extend32_s` (no other spelling).
    match v.desc, typ with
    | .cast inner (.valtype .i32), .signedtype .i64 .signed _ =>
      if t.valType? inner == some .i64 then
        return (← lowerWith lanes inner) ++ [.unOp (.i64 (.extendS .w32))]
      else defaultCast v typ
    | _, _ => defaultCast v typ
  | .sequence is => return (← is.mapM (lowerWith lanes)).flatten
  | _ => do
    for l in lanes do
      if let some r ← l.run hooks i then return r
    throw "not lowered yet: no registered lane owns this instruction"
where
  lowerSeq (is : List TypedInstr) : LowerM (List TInstr) := do
    return (← is.mapM (lowerWith lanes)).flatten
  /-- `default_cast`, numeric part: the conversion instruction from the operand's type
  to the target; the identity emits nothing. -/
  defaultCast (v : TypedInstr) (typ : CastType) : LowerM (List TInstr) := do
    let t ← read
    let code ← lowerWith lanes v
    match t.valType? i, t.valType? v with
    | none, _ | _, none => return code
    | some res, some inTy =>
      let sg : Full.Signage → Target.Signage | .signed => .signed | .unsigned => .unsigned
      let fk : ValType → Option FloatKind | .f32 => some .f32 | .f64 => some .f64 | _ => none
      let ik : ValType → Option IntKind | .i32 => some .i32 | .i64 => some .i64 | _ => none
      let instr : Option TInstr ← match typ with
        | .signedtype n s strict =>
          match inTy, n with
          | .i32, .i64 => pure (some (.i64ExtendI32 (sg s)))
          | src, .i32 | src, .i64 =>
            match fk src with
            | some f =>
              let op : IntUnOp := if strict then .trunc f (sg s) else .truncSat f (sg s)
              pure (some (.unOp (if n == .i32 then .i32 op else .i64 op)))
            | none => throw "no conversion for this signed cast"
          | src, .f32 | src, .f64 =>
            match ik src with
            | some k =>
              let op : FloatUnOp := .convert k (sg s)
              pure (some (.unOp (if n == .f32 then .f32 op else .f64 op)))
            | none => throw "no conversion for this signed cast"
        | _ =>
          match inTy, res with
          | .i64, .i32 => pure (some .i32WrapI64)
          | .f64, .f32 => pure (some .f32DemoteF64)
          | .f32, .f64 => pure (some .f64PromoteF32)
          | a, b => if a == b then pure none else throw "no conversion for this cast"
      return code ++ instr.toList
  negGeneral (ty : ValType) (ca : List TInstr) : LowerM (List TInstr) :=
    match ty with
    | .i32 => return [.const (.i32 "0")] ++ ca ++ [.binOp (.i32 .sub)]
    | .i64 => return [.const (.i64 "0")] ++ ca ++ [.binOp (.i64 .sub)]
    | .f32 => return ca ++ [.unOp (.f32 .neg)]
    | .f64 => return ca ++ [.unOp (.f64 .neg)]
    | _ => throw "`-` on a non-numeric value"


end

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
