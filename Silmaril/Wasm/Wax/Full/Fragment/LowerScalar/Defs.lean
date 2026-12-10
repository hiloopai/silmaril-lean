module

public import Silmaril.Wasm.Wax.Full.Fragment.Defs
public import Silmaril.Wasm.Wax.Elab.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Body.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Types.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Text.Resolve.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Bridge.Instr.Defs

@[expose] public section

/-! # Lowering commutation on the scalar subprofile: instruction selection

The first layer of universal fragment-to-full lowering commutation. It is stated on input
syntax: operators, cast targets and scalar types. It assumes neither equal compiled
outputs nor a checker's acceptance.

**Scalar subprofile.** The four numeric value types (`Scalar`). For each, both lowerings
select instructions from the operand types:
* fragment: `Elab.binopCode`, `Elab.plainCastCode`, `Elab.signedCastCode`, `Elab.valType`;
* full: `Lower.binop`, `Lower.castInstr` and `Lower.valType` (#7937), whose text instruction or
  type is then resolved (`Resolve.plain`, `Resolve.valType`) and bridged to Core
  (`Bridge.toCoreInstr`, `Bridge.toCoreVal`).

`fullInstrCore` is that full pipeline on one instruction, and `Thms` proves that the two
selections agree, including on which operator/type pairs are rejected.

What this layer does not cover (the next obligations, listed in
`docs/projects/wasm/wasm-wax-fragment-inclusion.md`):
* the dispatchers that call these tables (`Elab.value`/`stmt` vs `Elab.elabAt` and
  `Lower.lowerAt`);
* typing agreement (which operand type each side computes);
* literals;
* local index allocation.
-/

namespace Silmaril.Wasm.Wax.Full.Fragment

open Silmaril.Wasm

/-- The scalar numeric value types. -/
inductive Scalar where
  | i32 | i64 | f32 | f64
  deriving DecidableEq, Repr

/-- The fragment AST type. -/
def Scalar.wax : Scalar → Wax.ValType
  | .i32 => .i32 | .i64 => .i64 | .f32 => .f32 | .f64 => .f64

/-- The full AST type (`embedValType` of `wax`, `Thms`). -/
def Scalar.full : Scalar → Full.ValType
  | .i32 => .i32 | .i64 => .i64 | .f32 => .f32 | .f64 => .f64

/-- The Core type. -/
def Scalar.core : Scalar → Wasm.ValType
  | .i32 => .num (.int .i32) | .i64 => .num (.int .i64)
  | .f32 => .num (.float .f32) | .f64 => .num (.float .f64)

/-- A fragment numeric kind as a scalar. -/
def Scalar.ofNumKind : Wax.NumKind → Scalar
  | .i32 => .i32 | .i64 => .i64 | .f32 => .f32 | .f64 => .f64

/-- The full pipeline on one text instruction: resolve it in `env`/`ls`, then bridge it to
Core. -/
def fullInstrCore (env : Resolve.Env) (ls : Resolve.Labels) (i : Target.TInstr) : Option Wasm.Instr :=
  match Resolve.plain env ls i with
  | .ok b => (Bridge.toCoreInstr b).toOption
  | .error _ => none

/-- The full lowering of a binary operator at a scalar operand type, to Core. -/
def fullBinopCore (env : Resolve.Env) (ls : Resolve.Labels) (op : Full.BinOp) (k : Scalar) :
    Option Wasm.Instr :=
  (Lower.binop op k.full).toOption.bind (fullInstrCore env ls)

/-- The full lowering of a conversion to Core: the code after the operand's, `[]` for the
identity. -/
def fullCastCore (env : Resolve.Env) (ls : Resolve.Labels) (typ : Full.CastType) (src res : Scalar) :
    Option (List Wasm.Instr) :=
  match Lower.castInstr typ src.full res.full with
  | .ok none => some []
  | .ok (some ti) => (fullInstrCore env ls ti).map ([·])
  | .error _ => none

/-- The full lowering of a scalar type to Core. -/
def fullValTypeCore (remap : String → String) (env : Resolve.Env) (k : Scalar) :
    Option Wasm.ValType :=
  match Resolve.valType env (Lower.valType remap k.full) with
  | .ok b => (Bridge.toCoreVal b).toOption
  | .error _ => none

/-- Run a fragment elaboration step and keep its result, if it succeeds. -/
def runFrag {α : Type} (k : Elab.M α) (env : Elab.Env) (st : Elab.St) : Option (α × Elab.St) :=
  ((k.run env).run st).toOption

/-! ## The scalar expression subprofile -/

/-- The specification of a binary operator at a scalar operand type: its Core instruction,
`none` where WebAssembly has none. Neither implementation's table is used. -/
def specBinop (o : Wax.Binop) (k : Scalar) : Option Wasm.Instr :=
  let sg : Wax.Signage → Signedness := fun | .signed => .signed | .unsigned => .unsigned
  match k with
  | .i32 | .i64 =>
    let it : IntType := if k = .i32 then .i32 else .i64
    match o with
    | .add => some (.intBinOp it .add) | .sub => some (.intBinOp it .sub)
    | .mul => some (.intBinOp it .mul) | .div (some s) => some (.intBinOp it (.div (sg s)))
    | .rem s => some (.intBinOp it (.rem (sg s))) | .and => some (.intBinOp it .and)
    | .or => some (.intBinOp it .or) | .xor => some (.intBinOp it .xor)
    | .shl => some (.intBinOp it .shl) | .shr s => some (.intBinOp it (.shr (sg s)))
    | .eq => some (.intRelOp it .eq) | .ne => some (.intRelOp it .ne)
    | .lt (some s) => some (.intRelOp it (.lt (sg s))) | .gt (some s) => some (.intRelOp it (.gt (sg s)))
    | .le (some s) => some (.intRelOp it (.le (sg s))) | .ge (some s) => some (.intRelOp it (.ge (sg s)))
    | _ => none
  | .f32 | .f64 =>
    let ft : FloatType := if k = .f32 then .f32 else .f64
    match o with
    | .add => some (.floatBinOp ft .add) | .sub => some (.floatBinOp ft .sub)
    | .mul => some (.floatBinOp ft .mul) | .div none => some (.floatBinOp ft .div)
    | .eq => some (.floatRelOp ft .eq) | .ne => some (.floatRelOp ft .ne)
    | .lt none => some (.floatRelOp ft .lt) | .gt none => some (.floatRelOp ft .gt)
    | .le none => some (.floatRelOp ft .le) | .ge none => some (.floatRelOp ft .ge)
    | _ => none

/-- The result type of a binary operator: `i32` for a comparison. -/
def binopResult (o : Wax.Binop) (k : Scalar) : Scalar :=
  if Wax.Elab.isComparison o then .i32 else k

/-- A local environment: each scalar local's fragment index and type. -/
abbrev ScalarLocals := String → Option (Nat × Scalar)

/-- **The scalar expression subprofile**, with its specified Core code and type. It is
defined on input syntax by local types:
* reads of scalar locals;
* binary operators whose operands have the same scalar type and an instruction there;
* `!` on integers, and `-` on a non-literal operand.

Literals, casts, assignments, globals and every non-scalar form are excluded: `none`. -/
def scalarCode (Γ : ScalarLocals) : Wax.Instr → Option (List Wasm.Instr × Scalar)
  | .get x => do
    let (i, k) ← Γ x
    if h : i < 2 ^ 32 then pure ([.localGet ⟨⟨i, h⟩⟩], k) else none
  | .binop o a b => do
    let (ca, k) ← scalarCode Γ a
    let (cb, k') ← scalarCode Γ b
    if k = k' then
      let w ← specBinop o k
      pure (ca ++ cb ++ [w], binopResult o k)
    else none
  | .unop .not a => do
    let (c, k) ← scalarCode Γ a
    match k with
    | .i32 => pure (c ++ [.intTestOp .i32 .eqz], .i32)
    | .i64 => pure (c ++ [.intTestOp .i64 .eqz], .i32)
    | _ => none
  | .unop .neg a => do
    let (c, k) ← scalarCode Γ a
    match k with
    | .i32 => pure ([.intConst .i32 0] ++ c ++ [.intBinOp .i32 .sub], .i32)
    | .i64 => pure ([.intConst .i64 0] ++ c ++ [.intBinOp .i64 .sub], .i64)
    | .f32 => pure (c ++ [.floatUnOp .f32 .neg], .f32)
    | .f64 => pure (c ++ [.floatUnOp .f64 .neg], .f64)
  | _ => none

/-- Nesting depth of a scalar expression (fuel bound for both dispatchers). -/
def scalarDepth : Wax.Instr → Nat
  | .binop _ a b => max (scalarDepth a) (scalarDepth b) + 1
  | .unop _ a => scalarDepth a + 1
  | _ => 0

/-- The fragment's function context agrees with `Γ`. -/
def VarsAgree (Γ : ScalarLocals) (ctx : Wax.Elab.FCtx) : Prop :=
  ∀ x i k, Γ x = some (i, k) → ctx.vars.lookup x = some (i, k.core)

/-- The full lowering state and the resolver's local space agree with `Γ`: each scalar
local has a Wasm name that the resolver maps to the fragment's index. -/
def LocalsAgree (Γ : ScalarLocals) (s : Lower.LState) (renv : Resolve.Env) : Prop :=
  ∀ x i k, Γ x = some (i, k) →
    ∃ w, s.locals.lookup x = some w ∧ renv.locals.resolve "local" (.id w) = .ok i

/-- **Typing agreement** of a full typed tree with a scalar expression: the tree has the
expression's shape, carries no hints, and its typing gives every node the expression's
scalar type (`T.valType?`). This is the interface to the full elaborator: that it produces
such a tree for `embedInstr l e` is the remaining obligation (`docs`). -/
def TypedAs (T : Full.Typing) (Γ : ScalarLocals) : Wax.Instr → Full.TypedInstr → Prop
  | e@(.get x), τ =>
    τ.hints = {} ∧ (∃ l, τ.desc = .get ⟨x, l⟩) ∧ TypeOk T Γ e τ
  | e@(.binop o a b), τ =>
    τ.hints = {} ∧ (∃ l τa τb, τ.desc = .binOp ⟨embedBinop o, l⟩ τa τb ∧
      TypedAs T Γ a τa ∧ TypedAs T Γ b τb) ∧ TypeOk T Γ e τ
  | e@(.unop op a), τ =>
    τ.hints = {} ∧ (∃ l τa, τ.desc = .unOp ⟨embedUnop op, l⟩ τa ∧ TypedAs T Γ a τa) ∧
      TypeOk T Γ e τ
  | _, _ => False
where
  /-- The node's type is the expression's scalar type. -/
  TypeOk (T : Full.Typing) (Γ : ScalarLocals) (e : Wax.Instr) (τ : Full.TypedInstr) : Prop :=
    ∀ c k, scalarCode Γ e = some (c, k) → T.valType? τ = some k.full

/-- The full pipeline on a code sequence: each instruction resolved and bridged. -/
def codeCore (renv : Resolve.Env) (ls : Resolve.Labels) (code : List Target.TInstr) :
    Option (List Wasm.Instr) :=
  code.mapM (fullInstrCore renv ls)

end Silmaril.Wasm.Wax.Full.Fragment
