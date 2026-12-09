module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.Reify.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.FloatLit.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.IntOps.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamReify

@[expose] public section

/-! # Reified operands: constant trees and direct calls

`Reifies C code nt x w` (`Reify.Defs`) says that `code` decompiles, at every production stage, as
one inline operand of numeric type `nt` that needs no hoisting. The stages are validation (`checkSeq`), the typed
fold (`Fold.foldSeq Stack.oracle`) and conversion (`Convert.term`), and the expression has no
block parameters.

* `reifies_ctree`: every constant tree is reified in any context whose locals 0 and 1 have its
  type. This is a restatement of the single-tree facts behind `decompile_ctreeMod`, with no new
  proof.
* `reifies_call`: a direct `call f` is reified when all of the following hold:
  - the context gives `f` a function type `ps → rs` (`C.funcs[f]` and `funcOfDef?`);
  - `ps` is exactly the list of the operands' numeric types, in order;
  - `rs` is exactly one numeric type `rt`.

  The code is the operands' code in order, then `call f`, and the Wax expression is
  `f_f(w₁, …, wₙ)` with the operands in the same order. Zero operands are included. The result
  type comes from the callee's type, not from a premise about the call.
* `reifies_local`: local `k` of any numeric type (floats included) is reified, given only its
  entry `⟨.set, nt⟩` in the context.
* `reifies_int`: an integer constant of any type is reified in any context, as `litWax t b`.
* `floatLit_eq_floatWax` and `reifies_float`: a float constant of any type and bit pattern is
  reified in any context, as the explicit `floatWax t b` (`FloatLit.Defs`). This is the
  decompiler's reconstruction only, not float text readback.
* `reifies_fbin`: a float binary operator on two reified operands of its type is reified, as the
  explicit `fbinWax o w₁ w₂` (`FloatLit.Defs`).
* `reifies_fcmp`: a float comparison on two reified operands of its type is reified, with an
  `i32` result, as the explicit `fcmpWax o w₁ w₂` (`fcmpOp_eq` matches production's operator).
  Float unary operators are a folding hazard; see `reifies_funop` and `term_funop_foldable`.
* `reifies_icmp`, `reifies_eqz` and `reifies_select`: integer comparisons and `eqz` (with an
  `i32` result) and the untyped numeric `select`, as the explicit `icmpWax`, `eqzWax` and
  `selectWax` (`IntOps.Defs`).
* `reifies_funop` and `term_funop_foldable`: the folding hazard of float unary operators, both
  ways. If the operand's expression is not `Convert.foldable`, the operator is reified inline as
  `funopWax o w`. If it is foldable (a literal, unary operator or cast), production hoists it:
  conversion gives the statement `w` and then `funopWax o _`. `forest_funop_foldable` is the same
  as a function body. These are conversion-level statements; the module-level composition is
  `decompile_etreesMod` with a root `hoist` body (`ETrees.Thms`).
* `reifies_bin`: an integer binary operator on two reified operands of its width is reified,
  with expression `binBody o w₁ w₂`, so calls can sit under operators.
* `reifies_block` and `reifies_if`: value-typed control (`block (result t)`, and `if (result t)`
  with an `i32` condition) is reified when the condition is reified in `C` and the bodies are
  reified in the actual body context `C.withLabel [t]`. `reifies_nested` is a kernel-checked
  instance with an `if` around two nested blocks, under an operator.
* `assemble_cut`: production's general last-prefix cut (`cutPre`/`cutOps`), under explicit
  side conditions. `cut_noPre` is zero-prefix compatibility. `cut_two` and `cut_one_hazard`
  derive the two-operand and one-operand hazard shapes from it.
* `ReifiesP` and its composition theorems: statement prefixes through binary operators,
  comparisons and float unary operators, with production's exact cut. `exHoistLeft`,
  `exHoistRight` and `exHoistBoth` are kernel-checked nested instances.
* `fold_reified` and `forest_reified` give the whole-body consequences: a reified body folds to
  the single tree `x` and converts to the single statement `w`.

**Reconstruction only:** these theorems state the shape the decompiler reconstructs (stack
values, fold tree, Wax expression). They make no claim about effects or semantics, and a direct
call may have observable effects.

**No acyclicity premise:** decompile does not depend on whether calls are recursive. A direct
self-call is valid Wasm and decompiles the same way.

**Not covered:**
* calls whose callee has zero or several results (`reifies_call` requires exactly one);
* branches to labels (`br`, `br_if`, `br_table`), blocks with parameters, empty-result blocks,
  and `loop`. A branch makes the label-use list non-empty and the stack polymorphic, which
  `Reifies` cannot express; parameter blocks are forced to statements;
* operands that need hoisted statements;
* reference-typed parameters;
* `call_indirect`, `call_ref`, `return_call` and `return_call_ref`, which production decompile
  rejects as unsupported;
* assembling a module from reified bodies in general: it is proved for the constant-tree
  profile with calls (`KTrees.Thms`, `decompile_ktreesMod`);
* render, parse, lowering, float and binary readback.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm Silmaril.Wasm.Validation Silmaril.Wasm.Wax.Full.Decompile

/-- **Constant trees are reified** in any context whose locals 0 and 1 have the tree's type. -/
theorem reifies_ctree (C : Context) (t : Silmaril.Wasm.IntType)
    (hloc : ∀ k : Fin 2, C.locals[k.val]? = some ⟨.set, Ty.num (.int t)⟩) (c : CTree t) :
    Reifies C c.code (.int t) c.term c.wax :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ReifyP.reifies_ctree C t hloc c

/-- **A direct call on reified operands is reified**, for a callee with one numeric result whose
parameters are the operands' types in order. -/
theorem reifies_call (C : Context) (f : Silmaril.Wasm.FuncIdx) (d : DefType)
    (ps rs : Ty (.list .val)) (rt : Silmaril.Wasm.NumType) (hf : C.funcs[f.toNat]? = some d)
    (hd : funcOfDef? d = some (ps, rs))
    (as : List (Reified C)) (hps : ps.toList = as.map fun a => Ty.num a.nt)
    (hrs : rs.toList = [Ty.num rt]) :
    Reifies C (callCode f as) rt (callTerm f as) (reifiedCallWax f as) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ReifyP.reifies_call C f d ps rs rt hf hd as hps hrs

/-- **A binary operator on two reified operands of width `t` is reified**, with expression
`binBody o w₁ w₂`. -/
theorem reifies_bin {C : Context} {t : Silmaril.Wasm.IntType} (o : Silmaril.Wasm.IntBinOp)
    {ca cb : List Silmaril.Wasm.Instr} {xa xb : Fold.Term} {wa wb : Wax.Full.Instr Loc}
    (ha : Reifies C ca (.int t) xa wa) (hb : Reifies C cb (.int t) xb wb) :
    Reifies C (ca ++ cb ++ [.intBinOp t o]) (.int t)
      (.node (Fold.head (.intBinOp t o)) 0 [xa, xb] []) (binBody o wa wb) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ReifyP.reifies_bin o ha hb

/-- **A local of any numeric type is reified**, given only its entry in the context. -/
theorem reifies_local (C : Context) (k : Nat) (hk : k < 2 ^ 32) (nt : Silmaril.Wasm.NumType)
    (h : C.locals[k]? = some ⟨.set, Ty.num nt⟩) :
    Reifies C [.localGet ⟨⟨k, hk⟩⟩] nt (.node (Fold.head (.localGet ⟨⟨k, hk⟩⟩)) 0 [] [])
      (Convert.mk (.get (Convert.ident (Convert.localName k)))) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ReifyP.reifies_local C k hk nt h

/-- **An integer constant of any type is reified**, in any context. -/
theorem reifies_int (C : Context) (t : Silmaril.Wasm.IntType) (b : BitVec t.width) :
    Reifies C [.intConst t b] (.int t) (.node (Fold.head (.intConst t b)) 0 [] []) (litWax t b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ReifyP.reifies_int C t b

/-- **A value-typed block is reified** when its body is reified at the block's type in the
actual body context `C.withLabel [t]`, the context in which production validation checks the
body and production `Stack.body` folds it. -/
theorem reifies_block {C : Context} {code : List Silmaril.Wasm.Instr} {t : Silmaril.Wasm.NumType}
    {x : Fold.Term} {w : Wax.Full.Instr Loc} (h : Reifies (C.withLabel [Ty.num t]) code t x w) :
    Reifies C [.block (.value (.num t)) code] t
      (.node (Fold.head (.block (.value (.num t)) code)) 0 [] [[x]])
      (Convert.mk (.block none ⟨[], [Convert.numType t]⟩ (Convert.L [w]))) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ReifyP.reifies_block h

/-- **A value-typed `if` is reified** when its `i32` condition is reified in `C` and both
branches are reified at its type in the actual branch context `C.withLabel [t]`. -/
theorem reifies_if {C : Context} {cc ct ce : List Silmaril.Wasm.Instr} {t : Silmaril.Wasm.NumType}
    {xc xt xe : Fold.Term} {wc wt we : Wax.Full.Instr Loc}
    (hc : Reifies C cc (.int .i32) xc wc) (ht : Reifies (C.withLabel [Ty.num t]) ct t xt wt)
    (he : Reifies (C.withLabel [Ty.num t]) ce t xe we) :
    Reifies C (cc ++ [.if_ (.value (.num t)) ct ce]) t
      (.node (Fold.head (.if_ (.value (.num t)) ct ce)) 0 [xc] [[xt], [xe]])
      (Convert.mk (.if_ none ⟨[], [Convert.numType t]⟩ wc (Convert.L [wt])
        (some (Convert.L [we])))) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ReifyP.reifies_if hc ht he

/-! ## Kernel-checked nested instance -/

/-- A context whose local 0 is an `i32` parameter. -/
def exCtx : Context := { locals := [⟨.set, Ty.num (.int .i32)⟩] }

/-- `local.get 0` as an instruction. -/
def exGet : Silmaril.Wasm.Instr := .localGet ⟨⟨0, by decide⟩⟩

/-- The block type `(result i32)`. -/
def exBt : Silmaril.Wasm.BlockType := .value (.num (.int .i32))

/-- `x_0` as a Wax expression. -/
def exX0 : Wax.Full.Instr Loc := Convert.mk (.get (Convert.ident (Convert.localName 0)))

/-- `do i32 { e }` as a Wax expression. -/
def exDo (e : Wax.Full.Instr Loc) : Wax.Full.Instr Loc :=
  Convert.mk (.block none ⟨[], [Convert.numType (.int .i32)]⟩ (Convert.L [e]))

/-- **Kernel-checked: nested control.** In `exCtx`, the code
`if (result i32) [x_0] then (block (result i32) (block (result i32) x_0)) else 7, then * 2`
decompiles as `(if x_0 => i32 { do i32 { do i32 { x_0 } } } else { 7 }) * 2`. The inner blocks
are checked in the branch context under two extra labels. The Wax expression is stated
explicitly; the fold tree is left existential. -/
theorem reifies_nested : ∃ x : Fold.Term,
    Reifies exCtx
      ([exGet] ++ [.if_ exBt [.block exBt [.block exBt [exGet]]] [.intConst .i32 7]] ++
        [.intConst .i32 2] ++ [.intBinOp .i32 .mul])
      (.int .i32) x
      (binBody .mul
        (Convert.mk (.if_ none ⟨[], [Convert.numType (.int .i32)]⟩ exX0
          (Convert.L [exDo (exDo exX0)]) (some (Convert.L [litWax .i32 7]))))
        (litWax .i32 2)) :=
  ⟨_, reifies_bin .mul
    (reifies_if (reifies_local exCtx 0 (by decide) (.int .i32) rfl)
      (reifies_block (reifies_block (reifies_local _ 0 (by decide) (.int .i32) rfl)))
      (reifies_int _ .i32 7))
    (reifies_int exCtx .i32 2)⟩

/-- **The production float printer agrees with the explicit shape** `floatWax`: the magnitude
literal, under `-` exactly when the sign bit is set, ascribed at `f32`. -/
theorem floatLit_eq_floatWax (t : Silmaril.Wasm.FloatType) (b : BitVec t.width) :
    Convert.floatLit t b = floatWax t b :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ReifyP.floatLit_eq_floatWax t b

/-- **A float constant of any type and bit pattern is reified**, in any context. -/
theorem reifies_float (C : Context) (t : Silmaril.Wasm.FloatType) (b : BitVec t.width) :
    Reifies C [.floatConst t b] (.float t) (.node (Fold.head (.floatConst t b)) 0 [] [])
      (floatWax t b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ReifyP.reifies_float C t b

/-- **A float binary operator on two reified operands of its type is reified**, with expression
`fbinWax o w₁ w₂`: infix `+ - * /`, or the methods `min`, `max`, `copysign`. -/
theorem reifies_fbin {C : Context} {t : Silmaril.Wasm.FloatType} (o : Silmaril.Wasm.FloatBinOp)
    {ca cb : List Silmaril.Wasm.Instr} {xa xb : Fold.Term} {wa wb : Wax.Full.Instr Loc}
    (ha : Reifies C ca (.float t) xa wa) (hb : Reifies C cb (.float t) xb wb) :
    Reifies C (ca ++ cb ++ [.floatBinOp t o]) (.float t)
      (.node (Fold.head (.floatBinOp t o)) 0 [xa, xb] []) (fbinWax o wa wb) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ReifyP.reifies_fbin o ha hb

/-- **A float comparison on two reified operands of its type is reified**, with an `i32` result
and expression `fcmpWax o w₁ w₂`. -/
theorem reifies_fcmp {C : Context} {t : Silmaril.Wasm.FloatType} (o : Silmaril.Wasm.FloatRelOp)
    {ca cb : List Silmaril.Wasm.Instr} {xa xb : Fold.Term} {wa wb : Wax.Full.Instr Loc}
    (ha : Reifies C ca (.float t) xa wa) (hb : Reifies C cb (.float t) xb wb) :
    Reifies C (ca ++ cb ++ [.floatRelOp t o]) (.int .i32)
      (.node (Fold.head (.floatRelOp t o)) 0 [xa, xb] []) (fcmpWax o wa wb) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ReifyP.reifies_fcmp o ha hb

/-- The explicit comparison operator is production's `Convert.floatRelOp`. -/
theorem fcmpOp_eq (o : Silmaril.Wasm.FloatRelOp) : Convert.floatRelOp o = fcmpOp o :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ReifyP.fcmpOp_eq o

/-- **An integer comparison on two reified operands of its type is reified**, with an `i32`
result and expression `icmpWax o w₁ w₂`. -/
theorem reifies_icmp {C : Context} {t : Silmaril.Wasm.IntType} (o : Silmaril.Wasm.IntRelOp)
    {ca cb : List Silmaril.Wasm.Instr} {xa xb : Fold.Term} {wa wb : Wax.Full.Instr Loc}
    (ha : Reifies C ca (.int t) xa wa) (hb : Reifies C cb (.int t) xb wb) :
    Reifies C (ca ++ cb ++ [.intRelOp t o]) (.int .i32)
      (.node (Fold.head (.intRelOp t o)) 0 [xa, xb] []) (icmpWax o wa wb) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ReifyP.reifies_icmp o ha hb

/-- The explicit comparison operator is production's `Convert.intRelOp`. -/
theorem icmpOp_eq (o : Silmaril.Wasm.IntRelOp) : Convert.intRelOp o = icmpOp o :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ReifyP.icmpOp_eq o

/-- **`eqz` on a reified integer operand is reified**, with an `i32` result and expression `!w`. -/
theorem reifies_eqz {C : Context} {t : Silmaril.Wasm.IntType} {ca : List Silmaril.Wasm.Instr}
    {xa : Fold.Term} {wa : Wax.Full.Instr Loc} (ha : Reifies C ca (.int t) xa wa) :
    Reifies C (ca ++ [.intTestOp t .eqz]) (.int .i32)
      (.node (Fold.head (.intTestOp t .eqz)) 0 [xa] []) (eqzWax wa) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ReifyP.reifies_eqz ha

/-- **The untyped `select` on reified operands is reified**: two operands of the same numeric type
and an `i32` condition, with expression `c ? a : b`. -/
theorem reifies_select {C : Context} {nt : Silmaril.Wasm.NumType}
    {ca cb cc : List Silmaril.Wasm.Instr} {xa xb xc : Fold.Term} {wa wb wc : Wax.Full.Instr Loc}
    (ha : Reifies C ca nt xa wa) (hb : Reifies C cb nt xb wb)
    (hc : Reifies C cc (.int .i32) xc wc) :
    Reifies C (ca ++ cb ++ cc ++ [.select none]) nt
      (.node (Fold.head (.select none)) 0 [xa, xb, xc] []) (selectWax wc wa wb) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ReifyP.reifies_select ha hb hc

/-- **A float unary operator on a reified, non-foldable operand is reified**, with expression
`funopWax o w` (`-w`, or `w.name()`). The premise `Convert.foldable w = false` is production's
own guard: float unary operators are a folding hazard (`needsUnfoldable`). -/
theorem reifies_funop {C : Context} {t : Silmaril.Wasm.FloatType} (o : Silmaril.Wasm.FloatUnOp)
    {ca : List Silmaril.Wasm.Instr} {xa : Fold.Term} {wa : Wax.Full.Instr Loc}
    (ha : Reifies C ca (.float t) xa wa) (hf : Convert.foldable wa = false) :
    Reifies C (ca ++ [.floatUnOp t o]) (.float t)
      (.node (Fold.head (.floatUnOp t o)) 0 [xa] []) (funopWax o wa) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ReifyP.reifies_funop o ha hf

/-- **The folding hazard, exactly**: on a reified operand whose expression is foldable, production
conversion hoists the operand as a statement and applies the operator to a hole. -/
theorem term_funop_foldable {C : Context} {t : Silmaril.Wasm.FloatType}
    (o : Silmaril.Wasm.FloatUnOp) {ca : List Silmaril.Wasm.Instr} {xa : Fold.Term}
    {wa : Wax.Full.Instr Loc} (ha : Reifies C ca (.float t) xa wa)
    (hf : Convert.foldable wa = true) (tys : List Silmaril.Wasm.SubType) (d : Nat) :
    Convert.term tys d (.node (Fold.head (.floatUnOp t o)) 0 [xa] []) =
      .ok ([wa], funopWax o Convert.hole, []) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ReifyP.term_funop_foldable o ha hf tys d

/-- **The hoisted output as a function body** (conversion level): a float unary operator on a
reified foldable operand converts, as a forest of one tree, to the two statements `wa` and
`funopWax o _`. -/
theorem forest_funop_foldable {C : Context} {t : Silmaril.Wasm.FloatType}
    (o : Silmaril.Wasm.FloatUnOp) {ca : List Silmaril.Wasm.Instr} {xa : Fold.Term}
    {wa : Wax.Full.Instr Loc} (ha : Reifies C ca (.float t) xa wa)
    (hf : Convert.foldable wa = true) (tys : List Silmaril.Wasm.SubType) (d : Nat) :
    Convert.forest tys d [.node (Fold.head (.floatUnOp t o)) 0 [xa] []] =
      .ok ([wa, funopWax o Convert.hole], []) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ReifyP.forest_funop_foldable o ha hf tys d

/-! ## Statement prefixes

`ReifiesP` (`Reify.Defs`) carries the statements that production emits before an expression.
These theorems compose it through operators with production's exact cut (`binPre`/`binArg`,
`unPre`/`unArg`). So a nested hoist cascades exactly as production does: hoisting in a second
operand forces the first operand to a statement, read back through a hole. -/

/-- **The general last-prefix cut** (conversion level): production's `Convert.assemble` emits
`cutPre` and applies the node to `cutOps`, under explicit side conditions. There must be no hole
operands and no bodies, full capacity, and operands with no block parameters and no label
uses. -/
theorem assemble_cut (tys : List Silmaril.Wasm.SubType) (d : Nat) (h : Silmaril.Wasm.Instr)
    (cs : List Convert.Conv) (hcap : Convert.capacity h cs.length = cs.length)
    (hnp : ∀ c ∈ cs, Convert.hasParams c.2.1 = false) (hlab : ∀ c ∈ cs, c.2.2 = [])
    {e : Wax.Full.Instr Loc} {u : List Nat}
    (hnode : Convert.node tys d h (cutOps (Convert.needsUnfoldable h) cs) [] = .ok (e, u)) :
    Convert.assemble tys d h 0 cs [] = .ok (cutPre (Convert.needsUnfoldable h) cs, e, u) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ReifyP.assemble_cut tys d h cs hcap hnp hlab hnode

/-- **Zero-prefix compatibility**: with no prefixes and no hazard, the cut emits nothing and keeps
every expression explicit. -/
theorem cut_noPre (cs : List Convert.Conv) (h0 : ∀ c ∈ cs, c.1 = []) :
    cutPre false cs = [] ∧ cutOps false cs = cs.map (·.2.1) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ReifyP.cut_noPre cs h0

/-- The two-operand shape is the general cut at two operands without a hazard. -/
theorem cut_two (pa pb : List (Wax.Full.Instr Loc)) (wa wb : Wax.Full.Instr Loc) :
    cutPre false [(pa, wa, []), (pb, wb, [])] = binPre pa wa pb ∧
      cutOps false [(pa, wa, []), (pb, wb, [])] = [binArg wa pb, wb] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ReifyP.cut_two pa pb wa wb

/-- The one-operand hazard shape is the general cut at one operand under a hazard. -/
theorem cut_one_hazard (p : List (Wax.Full.Instr Loc)) (w : Wax.Full.Instr Loc) :
    cutPre true [(p, w, [])] = unPre p w ∧ cutOps true [(p, w, [])] = [unArg w] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ReifyP.cut_one_hazard p w

/-- `Reifies` is `ReifiesP` with no prefix. -/
theorem reifiesP_of_reifies {C : Context} {code : List Silmaril.Wasm.Instr}
    {nt : Silmaril.Wasm.NumType} {x : Fold.Term} {w : Wax.Full.Instr Loc}
    (h : Reifies C code nt x w) : ReifiesP C code nt x [] w :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ReifyP.reifiesP_of_reifies h

/-- `ReifiesP` with no prefix is `Reifies`. -/
theorem reifies_of_reifiesP {C : Context} {code : List Silmaril.Wasm.Instr}
    {nt : Silmaril.Wasm.NumType} {x : Fold.Term} {w : Wax.Full.Instr Loc}
    (h : ReifiesP C code nt x [] w) : Reifies C code nt x w :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ReifyP.reifies_of_reifiesP h

/-- **Integer binary operators compose prefixes** by production's cut. -/
theorem reifiesP_bin {C : Context} {t : Silmaril.Wasm.IntType} (o : Silmaril.Wasm.IntBinOp)
    {ca cb : List Silmaril.Wasm.Instr} {xa xb : Fold.Term} {pa pb : List (Wax.Full.Instr Loc)}
    {wa wb : Wax.Full.Instr Loc}
    (ha : ReifiesP C ca (.int t) xa pa wa) (hb : ReifiesP C cb (.int t) xb pb wb) :
    ReifiesP C (ca ++ cb ++ [.intBinOp t o]) (.int t)
      (.node (Fold.head (.intBinOp t o)) 0 [xa, xb] []) (binPre pa wa pb)
      (binBody o (binArg wa pb) wb) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ReifyP.reifiesP_bin o ha hb

/-- **Float binary operators compose prefixes** by production's cut. -/
theorem reifiesP_fbin {C : Context} {t : Silmaril.Wasm.FloatType} (o : Silmaril.Wasm.FloatBinOp)
    {ca cb : List Silmaril.Wasm.Instr} {xa xb : Fold.Term} {pa pb : List (Wax.Full.Instr Loc)}
    {wa wb : Wax.Full.Instr Loc}
    (ha : ReifiesP C ca (.float t) xa pa wa) (hb : ReifiesP C cb (.float t) xb pb wb) :
    ReifiesP C (ca ++ cb ++ [.floatBinOp t o]) (.float t)
      (.node (Fold.head (.floatBinOp t o)) 0 [xa, xb] []) (binPre pa wa pb)
      (fbinWax o (binArg wa pb) wb) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ReifyP.reifiesP_fbin o ha hb

/-- **Float comparisons compose prefixes** by production's cut. -/
theorem reifiesP_fcmp {C : Context} {t : Silmaril.Wasm.FloatType} (o : Silmaril.Wasm.FloatRelOp)
    {ca cb : List Silmaril.Wasm.Instr} {xa xb : Fold.Term} {pa pb : List (Wax.Full.Instr Loc)}
    {wa wb : Wax.Full.Instr Loc}
    (ha : ReifiesP C ca (.float t) xa pa wa) (hb : ReifiesP C cb (.float t) xb pb wb) :
    ReifiesP C (ca ++ cb ++ [.floatRelOp t o]) (.int .i32)
      (.node (Fold.head (.floatRelOp t o)) 0 [xa, xb] []) (binPre pa wa pb)
      (fcmpWax o (binArg wa pb) wb) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ReifyP.reifiesP_fcmp o ha hb

/-- **Integer comparisons compose prefixes** by production's cut. -/
theorem reifiesP_icmp {C : Context} {t : Silmaril.Wasm.IntType} (o : Silmaril.Wasm.IntRelOp)
    {ca cb : List Silmaril.Wasm.Instr} {xa xb : Fold.Term} {pa pb : List (Wax.Full.Instr Loc)}
    {wa wb : Wax.Full.Instr Loc}
    (ha : ReifiesP C ca (.int t) xa pa wa) (hb : ReifiesP C cb (.int t) xb pb wb) :
    ReifiesP C (ca ++ cb ++ [.intRelOp t o]) (.int .i32)
      (.node (Fold.head (.intRelOp t o)) 0 [xa, xb] []) (binPre pa wa pb)
      (icmpWax o (binArg wa pb) wb) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ReifyP.reifiesP_icmp o ha hb

/-- **A float unary operator composes a prefix** by production's folding-hazard cut: a foldable
operand joins the prefix and is read back through a hole. -/
theorem reifiesP_funop {C : Context} {t : Silmaril.Wasm.FloatType} (o : Silmaril.Wasm.FloatUnOp)
    {ca : List Silmaril.Wasm.Instr} {xa : Fold.Term} {pa : List (Wax.Full.Instr Loc)}
    {wa : Wax.Full.Instr Loc} (ha : ReifiesP C ca (.float t) xa pa wa) :
    ReifiesP C (ca ++ [.floatUnOp t o]) (.float t) (.node (Fold.head (.floatUnOp t o)) 0 [xa] [])
      (unPre pa wa) (funopWax o (unArg wa)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ReifyP.reifiesP_funop o ha

/-- The one-operand shape without a hazard: the prefix passes through. -/
theorem cut_one (p : List (Wax.Full.Instr Loc)) (w : Wax.Full.Instr Loc) :
    cutPre false [(p, w, [])] = p ∧ cutOps false [(p, w, [])] = [w] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ReifyP.cut_one p w

/-- **`eqz` passes a prefix through**: `(pa, !wa)`. -/
theorem reifiesP_eqz {C : Context} {t : Silmaril.Wasm.IntType} {ca : List Silmaril.Wasm.Instr}
    {xa : Fold.Term} {pa : List (Wax.Full.Instr Loc)} {wa : Wax.Full.Instr Loc}
    (ha : ReifiesP C ca (.int t) xa pa wa) :
    ReifiesP C (ca ++ [.intTestOp t .eqz]) (.int .i32)
      (.node (Fold.head (.intTestOp t .eqz)) 0 [xa] []) pa (eqzWax wa) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ReifyP.reifiesP_eqz ha

/-- **A direct call on prefixed operands**: production's general cut over the operands. -/
theorem reifiesP_call (C : Context) (f : Silmaril.Wasm.FuncIdx) (d : DefType)
    (ps rs : Ty (.list .val)) (rt : Silmaril.Wasm.NumType) (hf : C.funcs[f.toNat]? = some d)
    (hd : funcOfDef? d = some (ps, rs)) (as : List (ReifiedP C))
    (hps : ps.toList = as.map fun a => Ty.num a.nt) (hrs : rs.toList = [Ty.num rt]) :
    ReifiesP C (as.flatMap (·.code) ++ [.call f]) rt
      (.node (Fold.head (.call f)) 0 (as.map (·.term)) [])
      (cutPre false (ReifiedP.convs as))
      (Convert.mk (.call (Convert.mk (.get (Convert.ident (Convert.funcName f.toNat))))
        (cutOps false (ReifiedP.convs as)))) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ReifyP.reifiesP_call C f d ps rs rt hf hd as hps hrs

/-- **`select` on prefixed operands**: the general cut over its three operands, with the condition
tag first as production writes it. -/
theorem reifiesP_select {C : Context} {nt : Silmaril.Wasm.NumType}
    {ca cb cc : List Silmaril.Wasm.Instr} {xa xb xc : Fold.Term}
    {pa pb pc : List (Wax.Full.Instr Loc)} {wa wb wc : Wax.Full.Instr Loc}
    (ha : ReifiesP C ca nt xa pa wa) (hb : ReifiesP C cb nt xb pb wb)
    (hc : ReifiesP C cc (.int .i32) xc pc wc) :
    ReifiesP C (ca ++ cb ++ cc ++ [.select none]) nt
      (.node (Fold.head (.select none)) 0 [xa, xb, xc] [])
      (cutPre false [(pa, wa, []), (pb, wb, []), (pc, wc, [])])
      (selectWax ((cutOps false [(pa, wa, []), (pb, wb, []), (pc, wc, [])]).getD 2 Convert.hole)
        ((cutOps false [(pa, wa, []), (pb, wb, []), (pc, wc, [])]).getD 0 Convert.hole)
        ((cutOps false [(pa, wa, []), (pb, wb, []), (pc, wc, [])]).getD 1 Convert.hole)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ReifyP.reifiesP_select ha hb hc

/-- **A value-typed block with a prefixed body**: the body's prefix stays inside the block. -/
theorem reifiesP_block {C : Context} {code : List Silmaril.Wasm.Instr} {t : Silmaril.Wasm.NumType}
    {x : Fold.Term} {pre : List (Wax.Full.Instr Loc)} {w : Wax.Full.Instr Loc}
    (h : ReifiesP (C.withLabel [Ty.num t]) code t x pre w) :
    ReifiesP C [.block (.value (.num t)) code] t
      (.node (Fold.head (.block (.value (.num t)) code)) 0 [] [[x]]) []
      (Convert.mk (.block none ⟨[], [Convert.numType t]⟩ (Convert.L (pre ++ [w])))) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ReifyP.reifiesP_block h

/-- **A value-typed `if` with prefixes**: the condition's prefix becomes the `if`'s prefix, and
each branch's prefix stays inside its branch. -/
theorem reifiesP_if {C : Context} {cc ct ce : List Silmaril.Wasm.Instr}
    {t : Silmaril.Wasm.NumType} {xc xt xe : Fold.Term} {pc pt pe : List (Wax.Full.Instr Loc)}
    {wc wt we : Wax.Full.Instr Loc} (hc : ReifiesP C cc (.int .i32) xc pc wc)
    (ht : ReifiesP (C.withLabel [Ty.num t]) ct t xt pt wt)
    (he : ReifiesP (C.withLabel [Ty.num t]) ce t xe pe we) :
    ReifiesP C (cc ++ [.if_ (.value (.num t)) ct ce]) t
      (.node (Fold.head (.if_ (.value (.num t)) ct ce)) 0 [xc] [[xt], [xe]]) pc
      (Convert.mk (.if_ none ⟨[], [Convert.numType t]⟩ wc (Convert.L (pt ++ [wt]))
        (some (Convert.L (pe ++ [we]))))) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ReifyP.reifiesP_if hc ht he

/-- A prefix-reified body converts, as a function body, to its prefix and then its expression. -/
theorem forest_reifiedP {C : Context} {code : List Silmaril.Wasm.Instr}
    {nt : Silmaril.Wasm.NumType} {x : Fold.Term} {pre : List (Wax.Full.Instr Loc)}
    {w : Wax.Full.Instr Loc} (h : ReifiesP C code nt x pre w) (tys : List Silmaril.Wasm.SubType)
    (d : Nat) : Convert.forest tys d [x] = .ok (pre ++ [w], []) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ReifyP.forest_reifiedP h tys d

/-! ## Kernel-checked nested hoisting -/

/-- A context whose local 0 is an `f32` parameter. -/
def exCtxF : Context := { locals := [⟨.set, Ty.num (.float .f32)⟩] }

/-- The `f32` literal `4.0` and its decompiled expression. -/
def exLit : Silmaril.Wasm.Instr := .floatConst .f32 0x40800000#32
def exLitW : Wax.Full.Instr Loc := floatWax .f32 0x40800000#32

/-- `sqrt(4.0)` reified: the literal is foldable, so it is hoisted. -/
theorem exSqrt : ∃ x, ReifiesP exCtxF [exLit, .floatUnOp .f32 .sqrt] (.float .f32) x [exLitW]
    (funopWax .sqrt Convert.hole) :=
  ⟨_, reifiesP_funop .sqrt (reifiesP_of_reifies (reifies_float exCtxF .f32 _))⟩

/-- **Kernel-checked: hoisting in the first operand.** `sqrt(4.0) + x_0` decompiles to the
statements `[4.0]` and then `_.sqrt() + x_0`. -/
theorem exHoistLeft : ∃ x, ReifiesP exCtxF
    ([exLit, .floatUnOp .f32 .sqrt] ++ [.localGet ⟨⟨0, by decide⟩⟩] ++ [.floatBinOp .f32 .add])
    (.float .f32) x [exLitW]
    (fbinWax .add (funopWax .sqrt Convert.hole)
      (Convert.mk (.get (Convert.ident (Convert.localName 0))))) := by
  obtain ⟨_, ha⟩ := exSqrt
  exact ⟨_, reifiesP_fbin .add ha
    (reifiesP_of_reifies (reifies_local exCtxF 0 (by decide) (.float .f32) rfl))⟩

/-- **Kernel-checked: hoisting in the second operand cascades.** `x_0 + sqrt(4.0)` decompiles to
the statements `[x_0, 4.0]` and then `_ + _.sqrt()`: the first operand becomes a statement. -/
theorem exHoistRight : ∃ x, ReifiesP exCtxF
    ([.localGet ⟨⟨0, by decide⟩⟩] ++ [exLit, .floatUnOp .f32 .sqrt] ++ [.floatBinOp .f32 .add])
    (.float .f32) x [Convert.mk (.get (Convert.ident (Convert.localName 0))), exLitW]
    (fbinWax .add Convert.hole (funopWax .sqrt Convert.hole)) := by
  obtain ⟨_, hb⟩ := exSqrt
  exact ⟨_, reifiesP_fbin .add
    (reifiesP_of_reifies (reifies_local exCtxF 0 (by decide) (.float .f32) rfl)) hb⟩

/-- **Kernel-checked: hoisting in both operands.** `sqrt(4.0) * abs(4.0)` decompiles to
`[4.0, _.sqrt(), 4.0]` and then `_ * _.abs()`. -/
theorem exHoistBoth : ∃ x, ReifiesP exCtxF
    ([exLit, .floatUnOp .f32 .sqrt] ++ [exLit, .floatUnOp .f32 .abs] ++ [.floatBinOp .f32 .mul])
    (.float .f32) x [exLitW, funopWax .sqrt Convert.hole, exLitW]
    (fbinWax .mul Convert.hole (funopWax .abs Convert.hole)) := by
  obtain ⟨_, ha⟩ := exSqrt
  exact ⟨_, reifiesP_fbin .mul ha
    (reifiesP_funop .abs (reifiesP_of_reifies (reifies_float exCtxF .f32 _)))⟩

/-- A reified body folds to its single tree. -/
theorem fold_reified {C : Context} {code : List Silmaril.Wasm.Instr} {nt : Silmaril.Wasm.NumType}
    {x : Fold.Term} {w : Wax.Full.Instr Loc} (h : Reifies C code nt x w) :
    Fold.foldSeq Stack.oracle ⟨C, [], false⟩ [] code = [(x, 1)] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ReifyP.fold_body h

/-- A reified body's tree converts to its single statement. -/
theorem forest_reified {C : Context} {code : List Silmaril.Wasm.Instr}
    {nt : Silmaril.Wasm.NumType} {x : Fold.Term} {w : Wax.Full.Instr Loc}
    (h : Reifies C code nt x w) (tys : List Silmaril.Wasm.SubType) (d : Nat) :
    Convert.forest tys d [x] = .ok ([w], []) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ReifyP.forest_body h tys d

end Silmaril.Wasm.Wax.Full.Decompile.Param
