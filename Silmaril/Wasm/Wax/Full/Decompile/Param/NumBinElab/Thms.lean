module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.NumBinElab.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Body.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamNumBinElab

/-! # Numeric binary operators: production elaboration and lowering, every type and operator

These are generic dispatcher steps over the whole numeric binary-operator family, at the four
numeric types (`NumVT`: `i32`, `i64`, `f32`, `f64`) and for **every** operator valid at that type
(`NumBinOk`). They generalize the integer-only, operator-specific steps on main
(`OpTreeElab.elabAt_binOp_num`, `OpTreeElabInt.elabAt_binOp_int`) to floats and to comparisons.
Those files are not changed.

**Elaboration.** Two cells `ca`, `cb` both hold `.valtype T`.
* `typeBinOp_num`: production `typeBinOp` returns `(numBinStep op T st ca cb).1` and leaves the
  store `(numBinStep op T st ca cb).2`, with nothing else changed.
* `elabAt_binOp`: the production dispatcher at `n + 1` on `.binOp op a b`. Given the operands'
  elaborations at `n` (to `a'` on `ca`, then `b'` on `cb`) and their types, it returns
  `.binOp op a' b'` annotated with that result cell, and the state with that store. A numeric
  operand is never routed to the gc lane's reference equality.

**Lowering** (Wasm and the native WAT printer share `Lower`).
* `binop_ok`: every operator `NumBinOk` admits at a numeric type has a production instruction
  `Lower.binop op vt`. So elaboration and lowering agree on the family.
* `lowerAt_binOp`: production `Lower.lowerAt` at `n + 1` on a typed `.binOp op a b` with empty hints,
  whose left operand has value type `vt`. It emits the operands' code, then `Lower.binop op vt`.

**Premises.** Only the dispatcher's own `n + 1` and the operands' results. There is no caller fuel
bound and no production change.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.NumBinElab

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab

theorem typeBinOp_num (op : Located BinOp) (T : IValType) (hT : NumVT T.typ)
    (hop : NumBinOk T.typ op.desc = true) (ca cb : Cell) (env : ModuleEnv) (s : State)
    (hta : s.store.get ca = .valtype T) (htb : s.store.get cb = .valtype T) :
    ((typeBinOp op ca cb).run env).run s =
      .ok ((numBinStep op.desc T s.store ca cb).1,
        { s with store := (numBinStep op.desc T s.store ca cb).2 }) :=
  Proofs.Wasm.Wax.Full.Decompile.ParamNumBinElab.typeBinOp_num op T hT hop ca cb env s hta htb

/-- **The numeric binary step** of the production dispatcher, every numeric type and operator. -/
theorem elabAt_binOp (cfg : Config) (n : Nat) (op : Located BinOp) (a b : Instr Loc)
    (info : Loc) (hints : Hints) (env : ModuleEnv) (s s1 s2 : State) (a' b' : TypedInstr)
    (ca cb : Cell) (T : IValType) (hT : NumVT T.typ) (hop : NumBinOk T.typ op.desc = true)
    (ha : ((elabAt cfg n a).run env).run s = .ok (a', s1)) (hca : a'.info.cells = #[ca])
    (hb : ((elabAt cfg n b).run env).run s1 = .ok (b', s2)) (hcb : b'.info.cells = #[cb])
    (hta : s2.store.get ca = .valtype T) (htb : s2.store.get cb = .valtype T) :
    ((elabAt cfg (n + 1) (.mk (.binOp op a b) info hints)).run env).run s =
      .ok (.mk (.binOp op a' b') (annot #[(numBinStep op.desc T s2.store ca cb).1] info) hints,
        { s2 with store := (numBinStep op.desc T s2.store ca cb).2 }) :=
  Proofs.Wasm.Wax.Full.Decompile.ParamNumBinElab.elabAt_binOp cfg n op a b info hints env s s1 s2
    a' b' ca cb T hT hop ha hca hb hcb hta htb

/-- Every operator valid at a numeric type has a production Wasm instruction there. -/
theorem binop_ok (vt : ValType) (hT : NumVT vt) (op : BinOp) (hop : NumBinOk vt op = true) :
    ∃ ins, Lower.binop op vt = .ok ins :=
  Proofs.Wasm.Wax.Full.Decompile.ParamNumBinElab.binop_ok vt hT op hop

/-- **The numeric binary lowering step**. -/
theorem lowerAt_binOp (lanes : List Lower.LowerLane) (n : Nat) (T : Typing)
    (st st1 st2 : Lower.LState) (op : Located BinOp) (a b : TypedInstr) (ann : Annot) (h : Hints)
    (hh : Lower.Hints.isEmpty h = true) (vt : ValType) (hT : NumVT vt)
    (hva : T.valType? a = some vt) (ins : Target.TInstr) (hins : Lower.binop op.desc vt = .ok ins)
    (ca cb : List Target.TInstr)
    (hla : ((Lower.lowerAt lanes n a).run T).run st = .ok (ca, st1))
    (hlb : ((Lower.lowerAt lanes n b).run T).run st1 = .ok (cb, st2)) :
    ((Lower.lowerAt lanes (n + 1) (.mk (.binOp op a b) ann h)).run T).run st =
      .ok (ca ++ cb ++ [ins], st2) :=
  Proofs.Wasm.Wax.Full.Decompile.ParamNumBinElab.lowerAt_binOp lanes n T st st1 st2 op a b ann h hh
    vt hT hva ins hins ca cb hla hlb

end Silmaril.Wasm.Wax.Full.Decompile.Param.NumBinElab
