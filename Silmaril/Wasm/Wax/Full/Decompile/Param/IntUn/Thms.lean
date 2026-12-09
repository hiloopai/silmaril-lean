module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.IntUn.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Writes.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamIntUn

@[expose] public section

/-! # Integer unary operators: production reification

An integer unary operator `o` at type `t` on a reified operand is reified when the Wasm guard
`o.valid t` holds (`reifiesW_iunop`, `reifiesP_iunop`). The result is:
* **validation:** production types it `[int t] → [int t]`, and it records its operand's writes;
* **fold:** one node over the operand's tree;
* **conversion:** production's hazard cut. A foldable operand is hoisted as a statement and read
  back through a hole (`unPre`/`unArg`). The expression is `iunopWax`: the method call
  `a.name()`, or the double cast `(a as i32) as i64_s` for `i64.extend32_s`.

The double cast is itself `Convert.foldable`, so an enclosing unary operator hoists it
(`exNestedHoist`). Without the guard, production validation rejects the operator
(`checkInstr_intUnOp_invalid`, `checkSeq_iunop_invalid`, `exInvalidWidth`).

These are structural claims about production validation, the typed fold and conversion only.
There is no semantic preservation and no text or byte round trip. The module-level profile
that includes integer unary operators is `XTrees` (`XTree.iun`). -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Validation Silmaril.Wasm.Wax.Full

/-- **Production validation of an integer unary operator under the Wasm guard.** -/
theorem checkInstr_intUnOp (C : Context) (S : List CValType) (t : Silmaril.Wasm.IntType)
    (o : Silmaril.Wasm.IntUnOp) (hv : o.valid t = true) :
    checkInstr atomC tyOkC C (S ++ [Ty.num (.int t)]) (.intUnOp t o) =
      some (.normal 1 [] [Ty.num (.int t)]) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.IntUnP.checkInstr_intUnOp C S t o hv

/-- **Without the Wasm guard, production validation fails.** -/
theorem checkInstr_intUnOp_invalid (C : Context) (S : List CValType)
    (t : Silmaril.Wasm.IntType) (o : Silmaril.Wasm.IntUnOp) (hv : o.valid t = false) :
    checkInstr atomC tyOkC C S (.intUnOp t o) = none :=
  Proofs.Wasm.Wax.Full.Decompile.Param.IntUnP.checkInstr_intUnOp_invalid C S t o hv

/-- **Production's node is `iunopWax`**, in both forms. -/
theorem node_iunop (tys : List Silmaril.Wasm.SubType) (d : Nat) (t : Silmaril.Wasm.IntType)
    (o : Silmaril.Wasm.IntUnOp) (a : Instr Loc) :
    Convert.node tys d (.intUnOp t o) [a] [] = .ok (iunopWax o a, []) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.IntUnP.node_iunop tys d t o a

/-- **An integer unary operator on an operand with writes is reified**, under the Wasm guard,
with production's hazard cut. -/
theorem reifiesW_iunop {C : Context} {t : Silmaril.Wasm.IntType} (o : Silmaril.Wasm.IntUnOp)
    (hv : o.valid t = true) {ca : List Silmaril.Wasm.Instr} {ws : List Nat} {xa : Fold.Term}
    {pa : List (Instr Loc)} {wa : Instr Loc} (ha : ReifiesW C ca (.int t) ws xa pa wa) :
    ReifiesW C (ca ++ [.intUnOp t o]) (.int t) ws
      (.node (Fold.head (.intUnOp t o)) 0 [xa] []) (unPre pa wa) (iunopWax o (unArg wa)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.IntUnP.reifiesW_iunop o hv ha

/-- **An integer unary operator on a prefixed operand is reified**, under the Wasm guard. -/
theorem reifiesP_iunop {C : Context} {t : Silmaril.Wasm.IntType} (o : Silmaril.Wasm.IntUnOp)
    (hv : o.valid t = true) {ca : List Silmaril.Wasm.Instr} {xa : Fold.Term}
    {pa : List (Instr Loc)} {wa : Instr Loc} (ha : ReifiesP C ca (.int t) xa pa wa) :
    ReifiesP C (ca ++ [.intUnOp t o]) (.int t)
      (.node (Fold.head (.intUnOp t o)) 0 [xa] []) (unPre pa wa) (iunopWax o (unArg wa)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.IntUnP.reifiesP_iunop o hv ha

/-- **An invalid operator after any reified operand fails production validation.** -/
theorem checkSeq_iunop_invalid {C : Context} {t : Silmaril.Wasm.IntType}
    (o : Silmaril.Wasm.IntUnOp) (hv : o.valid t = false) {ca : List Silmaril.Wasm.Instr}
    {ws : List Nat} {xa : Fold.Term} {pa : List (Instr Loc)} {wa : Instr Loc}
    (ha : ReifiesW C ca (.int t) ws xa pa wa) (S : List CValType) (g : Option (List CValType))
    (rest : List Silmaril.Wasm.Instr) :
    checkSeq atomC tyOkC C S false g (ca ++ [.intUnOp t o] ++ rest) = none :=
  Proofs.Wasm.Wax.Full.Decompile.Param.IntUnP.checkSeq_iunop_invalid o hv ha S g rest

/-! ## Kernel-checked instances -/

/-- A context with an `i32` local 0 and an `i64` local 1, both initialized. -/
def exCtxU : Context :=
  { locals := [⟨.set, Ty.num (.int .i32)⟩, ⟨.set, Ty.num (.int .i64)⟩] }

/-- `x_k` as a Wax expression. -/
def ux (k : Nat) : Instr Loc := Convert.mk (.get (Convert.ident (Convert.localName k)))

/-- **Method form, inline**: `i32.clz` on `x_0` is `x_0.clz()`, with no statements. -/
theorem exClz : ∃ x, ReifiesP exCtxU [.localGet ⟨⟨0, by decide⟩⟩, .intUnOp .i32 .clz]
    (.int .i32) x [] (Convert.method "clz" (ux 0) []) :=
  ⟨_, reifiesP_iunop .clz rfl (reifiesP_of_reifies (reifies_local exCtxU 0 (by decide) _ rfl))⟩

/-- **Method form, hoisted operand**: `i32.popcnt` on the literal `5` hoists the literal. The
statement is `5`, and the expression is `_.popcnt()`. -/
theorem exPopcntLit : ∃ x, ReifiesP exCtxU [.intConst .i32 5, .intUnOp .i32 .popcnt]
    (.int .i32) x [litWax .i32 5] (Convert.method "popcnt" Convert.hole []) :=
  ⟨_, reifiesP_iunop .popcnt rfl (reifiesP_of_reifies (reifies_int exCtxU .i32 5))⟩

/-- `(x_1 as i32) as i64_s`, production's spelling of `i64.extend32_s` on `x_1`. -/
def ext32x1 : Instr Loc :=
  Convert.mk (.cast (Convert.mk (.cast (ux 1) (.valtype .i32))) (.signedtype .i64 .signed false))

/-- **Double-cast form**: `i64.extend32_s` on `x_1` is `(x_1 as i32) as i64_s`, with no
statements. -/
theorem exExtend32 : ∃ x, ReifiesP exCtxU [.localGet ⟨⟨1, by decide⟩⟩, .intUnOp .i64 (.extend .i32)]
    (.int .i64) x [] ext32x1 :=
  ⟨_, reifiesP_iunop (.extend .i32) rfl
    (reifiesP_of_reifies (reifies_local exCtxU 1 (by decide) _ rfl))⟩

/-- **Nested hoist**: `i64.clz` of `i64.extend32_s x_1`. The double cast is `Convert.foldable`,
so production hoists it under the enclosing hazard. The statement is
`(x_1 as i32) as i64_s`, and the expression is `_.clz()`. -/
theorem exNestedHoist : ∃ x, ReifiesP exCtxU
    [.localGet ⟨⟨1, by decide⟩⟩, .intUnOp .i64 (.extend .i32), .intUnOp .i64 .clz]
    (.int .i64) x [ext32x1] (Convert.method "clz" Convert.hole []) :=
  ⟨_, reifiesP_iunop .clz rfl (reifiesP_iunop (.extend .i32) rfl
    (reifiesP_of_reifies (reifies_local exCtxU 1 (by decide) _ rfl)))⟩

/-- **Invalid width is rejected**: `i32.extend32_s` fails the Wasm guard, and production
validation of `x_0; i32.extend32_s` against `i32` fails. -/
theorem exInvalidWidth :
    (Silmaril.Wasm.IntUnOp.extend .i32).valid .i32 = false ∧
      checkSeq atomC tyOkC exCtxU [] false (some [Ty.num (.int .i32)])
        [.localGet ⟨⟨0, by decide⟩⟩, .intUnOp .i32 (.extend .i32)] = none :=
  ⟨rfl, checkSeq_iunop_invalid (.extend .i32) rfl (reifiesW_of_reifiesP (reifiesP_of_reifies
    (reifies_local exCtxU 0 (by decide) (.int .i32) rfl))) [] _ []⟩

end Silmaril.Wasm.Wax.Full.Decompile.Param
