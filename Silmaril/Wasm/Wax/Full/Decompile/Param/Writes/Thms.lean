module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.Writes.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Reify.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamWrites

@[expose] public section

/-! # Local writes: production reification, stack effects and ordering

These are claims about production validation (`checkSeq`), the typed fold
(`Fold.foldSeq Stack.oracle`) and conversion (`Convert.term`, `Convert.forest`). They make no
claim about semantic equivalence, Wax text or bytes.

* **Context and stack effects.** `initLocals_self`: after a write to an initialized local,
  production's context `C.initLocals [k]` is `C`. `checkInstr_localSet` and
  `checkInstr_localTee` give the exact typed effects: `[t] → []` and `[t] → [t]`, both
  recording `[k]`.
* **Mismatch with `ReifiesP`.** Production records written locals in the result of `checkSeq`,
  so `local.tee` does not satisfy `ReifiesP.check`. `ReifiesW` adds the written locals `ws`
  explicitly (`withWrites`). `reifiesW_of_reifiesP` embeds every existing `ReifiesP` with
  `ws = []`.
* **Primitive reification.** `reifiesS_set`: `code ++ [local.set k]` is a statement
  `pre ++ [setWax k w]` writing `ws ++ [k]`. `reifiesW_tee`: `code ++ [local.tee k]` is a value
  of the same type, `teeWax k w`, with the operand's prefix `pre` in front.
* **Sequencing.** `forest_seq`: statements in sequence, then a final value. The writes are
  recorded in source order, the fold leaves one arity-0 entry per statement then the value, and
  the forest converts to each statement's prefix and statement, in order.
* **Ordering: a structural fold barrier.** A statement's entry has arity 0 and stops
  production's `takeArgs` (`takeArgs_stmt`). A later instruction therefore never takes, as an
  operand, a statement or any entry before it (`fold_bin_after_stmt`, `exOrder`), and those
  entries stay separate forest elements in source order. A write's operand prefix is emitted
  before the statement expression and kept in full (`reifiesS_set`, `reifiesW_tee`). This is
  fold and conversion structure only, not a claim that reads and writes keep their meaning.
  Writes are covered only for locals that are already `⟨.set, num t⟩`.
* **Writes inside expressions.** Every operand combinator of `Reify` has a write-tracking form:
  `reifiesW_two`, `reifiesW_hazard`, `reifiesW_one` and their instances (`bin`, `fbin`, `fcmp`,
  `icmp`, `funop`, `eqz`), and `reifiesW_select`, `reifiesW_call`, `reifiesW_block` and
  `reifiesW_if`. Validation appends the operands' writes in operand order. The fold and the
  conversion are the same production computations as for `ReifiesP`, with the same cut.
  - A block or `if` body's writes `ws` need `localsOk C ws` (production's check). They are not
    recorded for the structured instruction, whose own writes are `[]` (an `if` passes up only
    its condition's writes).
  - `exTeeAdd`, `exTeeSqrt` and `exTeeBlock` are kernel-checked instances. Under `sqrt`, a
    `tee` is not `Convert.foldable`, so production keeps a literal under it inline, where a bare
    literal is hoisted (`exSqrt`).
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Validation Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile

/-- **A write to an initialized local leaves production's context unchanged.** -/
theorem initLocals_self (C : Context) (k : Nat) (t : CValType)
    (h : C.locals[k]? = some ⟨.set, t⟩) : C.initLocals [k] = C :=
  Proofs.Wasm.Wax.Full.Decompile.Param.WritesP.initLocals_self C k t h

/-- **The stack effect of `local.set`**: `[t] → []`, recording `[k]`. -/
theorem checkInstr_localSet (C : Context) (S : List CValType) (x : Silmaril.Wasm.LocalIdx)
    (q : Init) (nt : Silmaril.Wasm.NumType) (h : C.locals[x.toNat]? = some ⟨q, Ty.num nt⟩) :
    checkInstr atomC tyOkC C (S ++ [Ty.num nt]) (.localSet x) = some (.normal 1 [x.toNat] []) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.WritesP.checkInstr_localSet C S x q nt h

/-- **The stack effect of `local.tee`**: `[t] → [t]`, recording `[k]`. -/
theorem checkInstr_localTee (C : Context) (S : List CValType) (x : Silmaril.Wasm.LocalIdx)
    (q : Init) (nt : Silmaril.Wasm.NumType) (h : C.locals[x.toNat]? = some ⟨q, Ty.num nt⟩) :
    checkInstr atomC tyOkC C (S ++ [Ty.num nt]) (.localTee x) =
      some (.normal 1 [x.toNat] [Ty.num nt]) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.WritesP.checkInstr_localTee C S x q nt h

/-- Every `ReifiesP` operand is a `ReifiesW` operand that writes nothing. -/
theorem reifiesW_of_reifiesP {C : Context} {code : List Silmaril.Wasm.Instr}
    {nt : Silmaril.Wasm.NumType} {x : Fold.Term} {pre : List (Instr Loc)} {w : Instr Loc}
    (h : ReifiesP C code nt x pre w) : ReifiesW C code nt [] x pre w :=
  Proofs.Wasm.Wax.Full.Decompile.Param.WritesP.reifiesW_of_reifiesP h

/-- **`local.set` on an initialized numeric local is a statement**: the operand's prefix, then
`setWax k w`, writing the operand's locals and then `k`. -/
theorem reifiesS_set {C : Context} {ca : List Silmaril.Wasm.Instr} {nt : Silmaril.Wasm.NumType}
    {ws : List Nat} {xa : Fold.Term} {pa : List (Instr Loc)} {wa : Instr Loc}
    (x : Silmaril.Wasm.LocalIdx) (h : C.locals[x.toNat]? = some ⟨.set, Ty.num nt⟩)
    (ha : ReifiesW C ca nt ws xa pa wa) :
    ReifiesS C (ca ++ [.localSet x]) (ws ++ [x.toNat])
      (.node (Fold.head (.localSet x)) 0 [xa] []) pa (setWax x.toNat wa) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.WritesP.reifiesS_set x h ha

/-- **`local.tee` on an initialized numeric local preserves the value**: same type, the
operand's prefix, then `teeWax k w`. -/
theorem reifiesW_tee {C : Context} {ca : List Silmaril.Wasm.Instr} {nt : Silmaril.Wasm.NumType}
    {ws : List Nat} {xa : Fold.Term} {pa : List (Instr Loc)} {wa : Instr Loc}
    (x : Silmaril.Wasm.LocalIdx) (h : C.locals[x.toNat]? = some ⟨.set, Ty.num nt⟩)
    (ha : ReifiesW C ca nt ws xa pa wa) :
    ReifiesW C (ca ++ [.localTee x]) nt (ws ++ [x.toNat])
      (.node (Fold.head (.localTee x)) 0 [xa] []) pa (teeWax x.toNat wa) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.WritesP.reifiesW_tee x h ha

/-- **A later instruction never takes a statement entry as an operand.** -/
theorem takeArgs_stmt (n : Nat) (x : Fold.Term) (stk : List Fold.Entry) :
    Fold.takeArgs n ((x, 0) :: stk) = ([], (x, 0) :: stk) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.WritesP.takeArgs_stmt n x stk

/-- **Statement sequencing.** Statements `ss` then a final value `e`. -/
theorem forest_seq {C : Context} (ss : List (ReifiedS C)) {ce : List Silmaril.Wasm.Instr}
    {nt : Silmaril.Wasm.NumType} {we : List Nat} {xe : Fold.Term} {pe : List (Instr Loc)}
    {e : Instr Loc} (he : ReifiesW C ce nt we xe pe e) :
    (∀ (S : List CValType) (g : Option (List CValType)) (rest : List Silmaril.Wasm.Instr),
      checkSeq atomC tyOkC C S false g (ss.flatMap (·.code) ++ ce ++ rest) =
        withWrites (ss.flatMap (·.ws) ++ we)
          (checkSeq atomC tyOkC C (S ++ [Ty.num nt]) false g rest)) ∧
    Fold.foldSeq Stack.oracle ⟨C, [], false⟩ [] (ss.flatMap (·.code) ++ ce) =
      (xe, 1) :: (ss.map fun s => (s.term, 0)).reverse ∧
    Fold.forest ((xe, 1) :: (ss.map fun s => (s.term, 0)).reverse) = ss.map (·.term) ++ [xe] ∧
    (∀ (tys : List Silmaril.Wasm.SubType) (d : Nat),
      Convert.forest tys d (ss.map (·.term) ++ [xe]) =
        .ok (ss.flatMap (fun s => s.pre ++ [s.wax]) ++ pe ++ [e], [])) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.WritesP.forest_seq ss he

/-- **Ordering through a binary operator**: after an operand, a statement and an operand, an
integer binary operator takes only the last operand and gets one hole. -/
theorem fold_bin_after_stmt (C : Context) (S : List CValType) (t : Silmaril.Wasm.IntType)
    (o : Silmaril.Wasm.IntBinOp) (xs xb : Fold.Term) (stk : List Fold.Entry)
    (rest : List Silmaril.Wasm.Instr) :
    Fold.foldSeq Stack.oracle ⟨C, S ++ [Ty.num (.int t), Ty.num (.int t)], false⟩
        ((xb, 1) :: (xs, 0) :: stk) (.intBinOp t o :: rest) =
      Fold.foldSeq Stack.oracle ⟨C, S ++ [Ty.num (.int t)], false⟩
        ((.node (Fold.head (.intBinOp t o)) 1 [xb] [], 1) :: (xs, 0) :: stk) rest :=
  Proofs.Wasm.Wax.Full.Decompile.Param.WritesP.fold_bin_after_stmt C S t o xs xb stk rest

/-! ## Operand combinators with recorded writes -/

/-- **Two operands without a folding hazard, with writes**: the writes are `wsa ++ wsb`. -/
theorem reifiesW_two {C : Context} {ca cb : List Silmaril.Wasm.Instr}
    {na nb tr : Silmaril.Wasm.NumType} {h : Silmaril.Wasm.Instr}
    {wsa wsb : List Nat} {xa xb : Fold.Term} {pa pb : List (Instr Loc)}
    {wa wb : Instr Loc}
    {f : Instr Loc → Instr Loc → Instr Loc}
    (ha : ReifiesW C ca na wsa xa pa wa) (hb : ReifiesW C cb nb wsb xb pb wb)
    (hci : ∀ S, checkInstr atomC tyOkC C (S ++ [Ty.num na, Ty.num nb]) h =
      some (.normal 2 [] [Ty.num tr]))
    (hbod : ∀ s, Fold.foldBodies Stack.oracle s h = [])
    (hcap : Convert.capacity (Fold.head h) 2 = 2)
    (hhaz : Convert.needsUnfoldable (Fold.head h) = false)
    (hnode : ∀ tys' d a b, Convert.node tys' d (Fold.head h) [a, b] [] = .ok (f a b, []))
    (hnp : ∀ a b, Convert.hasParams (f a b) = false) :
    ReifiesW C (ca ++ cb ++ [h]) tr (wsa ++ wsb) (.node (Fold.head h) 0 [xa, xb] [])
      (binPre pa wa pb) (f (binArg wa pb) wb) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.WritesP.reifiesW_two ha hb hci hbod hcap hhaz hnode hnp

/-- **One operand under a folding hazard, with writes.** -/
theorem reifiesW_hazard {C : Context} {ca : List Silmaril.Wasm.Instr}
    {na tr : Silmaril.Wasm.NumType} {h : Silmaril.Wasm.Instr}
    {ws : List Nat} {xa : Fold.Term} {pa : List (Instr Loc)}
    {wa : Instr Loc}
    {f : Instr Loc → Instr Loc}
    (ha : ReifiesW C ca na ws xa pa wa)
    (hci : ∀ S, checkInstr atomC tyOkC C (S ++ [Ty.num na]) h = some (.normal 1 [] [Ty.num tr]))
    (hbod : ∀ s, Fold.foldBodies Stack.oracle s h = [])
    (hcap : Convert.capacity (Fold.head h) 1 = 1)
    (hhaz : Convert.needsUnfoldable (Fold.head h) = true)
    (hnode : ∀ tys' d a, Convert.node tys' d (Fold.head h) [a] [] = .ok (f a, []))
    (hnp : ∀ a, Convert.hasParams (f a) = false) :
    ReifiesW C (ca ++ [h]) tr ws (.node (Fold.head h) 0 [xa] []) (unPre pa wa) (f (unArg wa)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.WritesP.reifiesW_hazard ha hci hbod hcap hhaz hnode hnp

/-- **One operand without a folding hazard, with writes.** -/
theorem reifiesW_one {C : Context} {ca : List Silmaril.Wasm.Instr} {na tr : Silmaril.Wasm.NumType}
    {h : Silmaril.Wasm.Instr}
    {ws : List Nat} {xa : Fold.Term} {pa : List (Instr Loc)}
    {wa : Instr Loc}
    {f : Instr Loc → Instr Loc}
    (ha : ReifiesW C ca na ws xa pa wa)
    (hci : ∀ S, checkInstr atomC tyOkC C (S ++ [Ty.num na]) h = some (.normal 1 [] [Ty.num tr]))
    (hbod : ∀ s, Fold.foldBodies Stack.oracle s h = [])
    (hcap : Convert.capacity (Fold.head h) 1 = 1)
    (hhaz : Convert.needsUnfoldable (Fold.head h) = false)
    (hnode : ∀ tys' d a, Convert.node tys' d (Fold.head h) [a] [] = .ok (f a, []))
    (hnp : ∀ a, Convert.hasParams (f a) = false) :
    ReifiesW C (ca ++ [h]) tr ws (.node (Fold.head h) 0 [xa] []) pa (f wa) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.WritesP.reifiesW_one ha hci hbod hcap hhaz hnode hnp

/-- Integer binary operators on operands with writes. -/
theorem reifiesW_bin {C : Context} {t : Silmaril.Wasm.IntType} (o : Silmaril.Wasm.IntBinOp)
    {ca cb : List Silmaril.Wasm.Instr}
    {wsa wsb : List Nat} {xa xb : Fold.Term} {pa pb : List (Instr Loc)}
    {wa wb : Instr Loc}
    (ha : ReifiesW C ca (.int t) wsa xa pa wa) (hb : ReifiesW C cb (.int t) wsb xb pb wb) :
    ReifiesW C (ca ++ cb ++ [.intBinOp t o]) (.int t) (wsa ++ wsb)
      (.node (Fold.head (.intBinOp t o)) 0 [xa, xb] []) (binPre pa wa pb)
      (binBody o (binArg wa pb) wb) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.WritesP.reifiesW_bin o ha hb

/-- Float binary operators on operands with writes. -/
theorem reifiesW_fbin {C : Context} {t : Silmaril.Wasm.FloatType} (o : Silmaril.Wasm.FloatBinOp)
    {ca cb : List Silmaril.Wasm.Instr}
    {wsa wsb : List Nat} {xa xb : Fold.Term} {pa pb : List (Instr Loc)}
    {wa wb : Instr Loc}
    (ha : ReifiesW C ca (.float t) wsa xa pa wa) (hb : ReifiesW C cb (.float t) wsb xb pb wb) :
    ReifiesW C (ca ++ cb ++ [.floatBinOp t o]) (.float t) (wsa ++ wsb)
      (.node (Fold.head (.floatBinOp t o)) 0 [xa, xb] []) (binPre pa wa pb)
      (fbinWax o (binArg wa pb) wb) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.WritesP.reifiesW_fbin o ha hb

/-- Float comparisons on operands with writes. -/
theorem reifiesW_fcmp {C : Context} {t : Silmaril.Wasm.FloatType} (o : Silmaril.Wasm.FloatRelOp)
    {ca cb : List Silmaril.Wasm.Instr}
    {wsa wsb : List Nat} {xa xb : Fold.Term} {pa pb : List (Instr Loc)}
    {wa wb : Instr Loc}
    (ha : ReifiesW C ca (.float t) wsa xa pa wa) (hb : ReifiesW C cb (.float t) wsb xb pb wb) :
    ReifiesW C (ca ++ cb ++ [.floatRelOp t o]) (.int .i32) (wsa ++ wsb)
      (.node (Fold.head (.floatRelOp t o)) 0 [xa, xb] []) (binPre pa wa pb)
      (fcmpWax o (binArg wa pb) wb) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.WritesP.reifiesW_fcmp o ha hb

/-- Integer comparisons on operands with writes. -/
theorem reifiesW_icmp {C : Context} {t : Silmaril.Wasm.IntType} (o : Silmaril.Wasm.IntRelOp)
    {ca cb : List Silmaril.Wasm.Instr}
    {wsa wsb : List Nat} {xa xb : Fold.Term} {pa pb : List (Instr Loc)}
    {wa wb : Instr Loc}
    (ha : ReifiesW C ca (.int t) wsa xa pa wa) (hb : ReifiesW C cb (.int t) wsb xb pb wb) :
    ReifiesW C (ca ++ cb ++ [.intRelOp t o]) (.int .i32) (wsa ++ wsb)
      (.node (Fold.head (.intRelOp t o)) 0 [xa, xb] []) (binPre pa wa pb)
      (icmpWax o (binArg wa pb) wb) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.WritesP.reifiesW_icmp o ha hb

/-- Float unary operators (a folding hazard) on an operand with writes. -/
theorem reifiesW_funop {C : Context} {t : Silmaril.Wasm.FloatType} (o : Silmaril.Wasm.FloatUnOp)
    {ca : List Silmaril.Wasm.Instr}
    {ws : List Nat} {xa : Fold.Term} {pa : List (Instr Loc)}
    {wa : Instr Loc} (ha : ReifiesW C ca (.float t) ws xa pa wa) :
    ReifiesW C (ca ++ [.floatUnOp t o]) (.float t) ws
      (.node (Fold.head (.floatUnOp t o)) 0 [xa] []) (unPre pa wa) (funopWax o (unArg wa)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.WritesP.reifiesW_funop o ha

/-- `eqz` on an operand with writes. -/
theorem reifiesW_eqz {C : Context} {t : Silmaril.Wasm.IntType} {ca : List Silmaril.Wasm.Instr}
    {ws : List Nat}
    {xa : Fold.Term} {pa : List (Instr Loc)} {wa : Instr Loc}
    (ha : ReifiesW C ca (.int t) ws xa pa wa) :
    ReifiesW C (ca ++ [.intTestOp t .eqz]) (.int .i32) ws
      (.node (Fold.head (.intTestOp t .eqz)) 0 [xa] []) pa (eqzWax wa) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.WritesP.reifiesW_eqz ha

/-- `select` on operands with writes, in operand order. -/
theorem reifiesW_select {C : Context} {nt : Silmaril.Wasm.NumType}
    {ca cb cc : List Silmaril.Wasm.Instr}
    {wsa wsb wsc : List Nat} {xa xb xc : Fold.Term} {pa pb pc : List (Instr Loc)}
    {wa wb wc : Instr Loc}
    (ha : ReifiesW C ca nt wsa xa pa wa) (hb : ReifiesW C cb nt wsb xb pb wb)
    (hc : ReifiesW C cc (.int .i32) wsc xc pc wc) :
    ReifiesW C (ca ++ cb ++ cc ++ [.select none]) nt (wsa ++ wsb ++ wsc)
      (.node (Fold.head (.select none)) 0 [xa, xb, xc] [])
      (cutPre false [(pa, wa, []), (pb, wb, []), (pc, wc, [])])
      (selectWax ((cutOps false [(pa, wa, []), (pb, wb, []), (pc, wc, [])]).getD 2 Convert.hole)
        ((cutOps false [(pa, wa, []), (pb, wb, []), (pc, wc, [])]).getD 0 Convert.hole)
        ((cutOps false [(pa, wa, []), (pb, wb, []), (pc, wc, [])]).getD 1 Convert.hole)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.WritesP.reifiesW_select ha hb hc

/-- **A direct call on operands with writes**, in operand order. -/
theorem reifiesW_call (C : Context) (f : Silmaril.Wasm.FuncIdx) (d : DefType)
    (ps rs : Ty (.list .val))
    (rt : Silmaril.Wasm.NumType) (hf : C.funcs[f.toNat]? = some d) (hd : funcOfDef? d = some
    (ps, rs))
    (as : List (ReifiedW C)) (hps : ps.toList = as.map fun a => Ty.num a.nt)
    (hrs : rs.toList = [Ty.num rt]) :
    ReifiesW C (as.flatMap (·.code) ++ [.call f]) rt (as.flatMap (·.ws))
      (.node (Fold.head (.call f)) 0 (as.map (·.term)) [])
      (cutPre false (ReifiedW.convs as))
      (Convert.mk (.call (Convert.mk (.get (Convert.ident (Convert.funcName f.toNat))))
        (cutOps false (ReifiedW.convs as)))) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.WritesP.reifiesW_call C f d ps rs rt hf hd as hps hrs

/-- A body with writes `ws` checks against its result type, recording `ws`. -/
theorem body_checkW {C : Context} {code : List Silmaril.Wasm.Instr} {t : Silmaril.Wasm.NumType}
    {ws : List Nat}
    {x : Fold.Term} {pre : List (Instr Loc)} {w : Instr Loc}
    (h : ReifiesW C code t ws x pre w) :
    checkSeq atomC tyOkC C [] false (some [Ty.num t]) code = some ([Ty.num t], ws, 0) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.WritesP.body_checkW h

/-- **A value-typed block whose body writes `ws`.** Production checks `localsOk` on the body's
writes and records none for the block itself, so the block's writes are `[]`. -/
theorem reifiesW_block {C : Context} {code : List Silmaril.Wasm.Instr} {t : Silmaril.Wasm.NumType}
    {ws : List Nat}
    {x : Fold.Term} {pre : List (Instr Loc)} {w : Instr Loc}
    (h : ReifiesW (C.withLabel [Ty.num t]) code t ws x pre w) (hws : localsOk C ws = true) :
    ReifiesW C [.block (.value (.num t)) code] t []
      (.node (Fold.head (.block (.value (.num t)) code)) 0 [] [[x]]) []
      (Convert.mk (.block none ⟨[], [Convert.numType t]⟩ (Convert.L (pre ++ [w])))) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.WritesP.reifiesW_block h hws

/-- **A value-typed `if` with writes.** The condition's writes pass up. The branches' writes are
checked by `localsOk` and, as for a block, not recorded outward. -/
theorem reifiesW_if {C : Context} {cc ct ce : List Silmaril.Wasm.Instr} {t : Silmaril.Wasm.NumType}
    {wsc wst wse : List Nat}
    {xc xt xe : Fold.Term}
    {pc pt pe : List (Instr Loc)} {wc wt we : Instr Loc}
    (hc : ReifiesW C cc (.int .i32) wsc xc pc wc)
    (ht : ReifiesW (C.withLabel [Ty.num t]) ct t wst xt pt wt)
    (he : ReifiesW (C.withLabel [Ty.num t]) ce t wse xe pe we)
    (hwt : localsOk C wst = true) (hwe : localsOk C wse = true) :
    ReifiesW C (cc ++ [.if_ (.value (.num t)) ct ce]) t wsc
      (.node (Fold.head (.if_ (.value (.num t)) ct ce)) 0 [xc] [[xt], [xe]]) pc
      (Convert.mk (.if_ none ⟨[], [Convert.numType t]⟩ wc (Convert.L (pt ++ [wt]))
        (some (Convert.L (pe ++ [we]))))) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.WritesP.reifiesW_if hc ht he hwt hwe

/-! ## Kernel-checked mixed write/read example -/

/-- A context with three `i32` locals, all initialized. -/
def exCtxW : Context :=
  { locals := [⟨.set, Ty.num (.int .i32)⟩, ⟨.set, Ty.num (.int .i32)⟩,
      ⟨.set, Ty.num (.int .i32)⟩] }

/-- Local index `k`. -/
def exL (k : Nat) (h : k < 2 ^ 32 := by decide) : Silmaril.Wasm.LocalIdx := ⟨⟨k, h⟩⟩

/-- `x_k` as a Wax expression. -/
def exXk (k : Nat) : Instr Loc := Convert.mk (.get (Convert.ident (Convert.localName k)))

/-- `local.get k` as a fold tree. -/
def exGetT (k : Nat) (h : k < 2 ^ 32 := by decide) : Fold.Term :=
  .node (Fold.head (.localGet (exL k h))) 0 [] []

/-- The statement `x_1 = x_0 + 1`, from `local.get 0; i32.const 1; i32.add; local.set 1`. -/
theorem exSet : ∃ x, ReifiesS exCtxW
    ([.localGet (exL 0)] ++ [.intConst .i32 1] ++ [.intBinOp .i32 .add] ++ [.localSet (exL 1)])
    [1] x [] (setWax 1 (binBody .add (exXk 0) (litWax .i32 1))) :=
  ⟨_, reifiesS_set (exL 1) rfl (reifiesW_of_reifiesP (reifiesP_of_reifies
    (reifies_bin .add (reifies_local exCtxW 0 (by decide) (.int .i32) rfl)
      (reifies_int exCtxW .i32 1))))⟩

/-- The value `tee x_2 = x_1 + x_0`, whose code has `local.get 1` after `exSet`'s `local.set 1`. -/
theorem exTee : ∃ x, ReifiesW exCtxW
    ([.localGet (exL 1)] ++ [.localGet (exL 0)] ++ [.intBinOp .i32 .add] ++ [.localTee (exL 2)])
    (.int .i32) [2] x [] (teeWax 2 (binBody .add (exXk 1) (exXk 0))) :=
  ⟨_, reifiesW_tee (exL 2) rfl (reifiesW_of_reifiesP (reifiesP_of_reifies
    (reifies_bin .add (reifies_local exCtxW 1 (by decide) (.int .i32) rfl)
      (reifies_local exCtxW 0 (by decide) (.int .i32) rfl))))⟩

/-- The mixed body: `local.set 1`, then a value containing `local.get 1` that ends in
`local.tee 2`. -/
def exBody : List Silmaril.Wasm.Instr :=
  [.localGet (exL 0), .intConst .i32 1, .intBinOp .i32 .add, .localSet (exL 1),
    .localGet (exL 1), .localGet (exL 0), .intBinOp .i32 .add, .localTee (exL 2)]

/-- **Kernel-checked: a mixed write/read body.** Production validation of `exBody` against
result `i32` succeeds and records the writes `[1, 2]` in source order. The body's forest
converts to the statement `x_1 = x_0 + 1` followed by `tee x_2 = x_1 + x_0`, in that order. -/
theorem exMixed :
    checkSeq atomC tyOkC exCtxW [] false (some [Ty.num (.int .i32)]) exBody =
      some ([Ty.num (.int .i32)], [1, 2], 0) ∧
    ∃ ts : List Fold.Term,
      Fold.forest (Fold.foldSeq Stack.oracle ⟨exCtxW, [], false⟩ [] exBody) = ts ∧
      ∀ tys d, Convert.forest tys d ts =
        .ok ([setWax 1 (binBody .add (exXk 0) (litWax .i32 1)),
          teeWax 2 (binBody .add (exXk 1) (exXk 0))], []) := by
  obtain ⟨xs, hs⟩ := exSet
  obtain ⟨xe, he⟩ := exTee
  obtain ⟨hc, hf, hfo, hcv⟩ := forest_seq [⟨_, _, xs, _, _, hs⟩] he
  refine ⟨?_, _, rfl, fun tys d => ?_⟩
  · have h : checkSeq atomC tyOkC exCtxW [] false (some [Ty.num (.int .i32)]) exBody = _ :=
      hc [] (some [Ty.num (.int .i32)]) []
    rw [h]
    with_unfolding_all rfl
  · have h : Fold.foldSeq Stack.oracle ⟨exCtxW, [], false⟩ [] exBody = _ := hf
    rw [h, hfo, hcv]
    rfl

/-- **Kernel-checked: a write stops operand folding.** In
`local.get 0; i32.const 5; local.set 0; local.get 0; i32.add`, the `add` takes only the
`local.get` after the `local.set`. The `local.get` before it stays first in the forest, the
`local.set` stays second, and the `add` keeps one hole. -/
theorem exOrder :
    Fold.forest (Fold.foldSeq Stack.oracle ⟨exCtxW, [], false⟩ []
      [.localGet (exL 0), .intConst .i32 5, .localSet (exL 0), .localGet (exL 0),
        .intBinOp .i32 .add]) =
      [exGetT 0,
        .node (Fold.head (.localSet (exL 0))) 0 [.node (Fold.head (.intConst .i32 5)) 0 [] []] [],
        .node (Fold.head (.intBinOp .i32 .add)) 1 [exGetT 0] []] := by
  have h0 : ∀ S stk rest, Fold.foldSeq Stack.oracle ⟨exCtxW, S, false⟩ stk
      ([.localGet (exL 0)] ++ rest) = Fold.foldSeq Stack.oracle
        ⟨exCtxW, S ++ [Ty.num (.int .i32)], false⟩ ((exGetT 0, 1) :: stk) rest :=
    (reifies_local exCtxW 0 (by decide) (.int .i32) rfl).fold
  have hs := (reifiesS_set (exL 0) rfl
    (reifiesW_of_reifiesP (reifiesP_of_reifies (reifies_int exCtxW .i32 5)))).fold
  rw [show [Silmaril.Wasm.Instr.localGet (exL 0), .intConst .i32 5, .localSet (exL 0),
      .localGet (exL 0), .intBinOp .i32 .add] =
      [.localGet (exL 0)] ++ (([.intConst .i32 5] ++ [.localSet (exL 0)]) ++
        ([.localGet (exL 0)] ++ [.intBinOp .i32 .add])) from rfl,
    h0, hs, h0,
    show ([] : List CValType) ++ [Ty.num (.int .i32)] ++ [Ty.num (.int .i32)] =
      [] ++ [Ty.num (.int .i32), Ty.num (.int .i32)] from rfl,
    fold_bin_after_stmt exCtxW [] .i32 .add]
  rfl

/-- **Kernel-checked: the ordered forest converts in order.** The forest of `exOrder` converts to
`x_0`, then `x_0 = 5`, then `_ + x_0`. The earlier `x_0` stays a separate statement ahead of
the `x_0 = 5` statement, and the `add` keeps a hole for it. -/
theorem exOrderConv (tys : List Silmaril.Wasm.SubType) (d : Nat) :
    Convert.forest tys d
      [exGetT 0,
        .node (Fold.head (.localSet (exL 0))) 0 [.node (Fold.head (.intConst .i32 5)) 0 [] []] [],
        .node (Fold.head (.intBinOp .i32 .add)) 1 [exGetT 0] []] =
      .ok ([exXk 0, setWax 0 (litWax .i32 5), binBody .add Convert.hole (exXk 0)], []) := by
  with_unfolding_all rfl

/-! ## Kernel-checked `tee` inside expressions -/

/-- **Kernel-checked: `tee` as an operator operand.** `local.get 0; local.tee 1; local.get 1;
i32.add` decompiles as `(tee x_1 = x_0) + x_1`, writing `[1]`. The `tee` stays inline, and the
function-body check against `i32` records the write. -/
theorem exTeeAdd :
    ∃ x, ReifiesW exCtxW ([.localGet (exL 0)] ++ [.localTee (exL 1)] ++ [.localGet (exL 1)] ++
        [.intBinOp .i32 .add]) (.int .i32) [1] x [] (binBody .add (teeWax 1 (exXk 0)) (exXk 1)) ∧
      checkSeq atomC tyOkC exCtxW [] false (some [Ty.num (.int .i32)])
        [.localGet (exL 0), .localTee (exL 1), .localGet (exL 1), .intBinOp .i32 .add] =
        some ([Ty.num (.int .i32)], [1], 0) := by
  have h := reifiesW_bin .add
    (reifiesW_tee (exL 1) rfl (reifiesW_of_reifiesP (reifiesP_of_reifies
      (reifies_local exCtxW 0 (by decide) (.int .i32) rfl))))
    (reifiesW_of_reifiesP (reifiesP_of_reifies
      (reifies_local exCtxW 1 (by decide) (.int .i32) rfl)))
  exact ⟨_, h, body_checkW h⟩

/-- A context with two `f32` locals, both initialized. -/
def exCtxWF : Context :=
  { locals := [⟨.set, Ty.num (.float .f32)⟩, ⟨.set, Ty.num (.float .f32)⟩] }

/-- **Kernel-checked: a `tee` blocks the float unary hoist.** In `f32.const 4.0; local.tee 1;
f32.sqrt`, the operand of `sqrt` is the `tee`, which is not `Convert.foldable`. So production's
cut hoists nothing, and the result is the single expression `(tee x_1 = 4.0).sqrt()`. Without
the `tee`, `sqrt(4.0)` hoists the literal (`exSqrt`). -/
theorem exTeeSqrt : ∃ x, ReifiesW exCtxWF
    ([.floatConst .f32 0x40800000#32] ++ [.localTee (exL 1)] ++ [.floatUnOp .f32 .sqrt])
    (.float .f32) [1] x [] (funopWax .sqrt (teeWax 1 (floatWax .f32 0x40800000#32))) :=
  ⟨_, reifiesW_funop .sqrt (reifiesW_tee (exL 1) rfl
    (reifiesW_of_reifiesP (reifiesP_of_reifies (reifies_float exCtxWF .f32 _))))⟩

/-- **Kernel-checked: a block whose body writes.** `block (result i32) (local.get 0;
local.tee 1)` decompiles as `do i32 { tee x_1 = x_0 }`. The body records `[1]`, and production
records no writes for the block itself, so the block's writes are `[]`. -/
theorem exTeeBlock : ∃ x, ReifiesW exCtxW
    [.block (.value (.num (.int .i32))) ([.localGet (exL 0)] ++ [.localTee (exL 1)])] (.int .i32)
    [] x [] (Convert.mk (.block none ⟨[], [Convert.numType (.int .i32)]⟩
      (Convert.L ([] ++ [teeWax 1 (exXk 0)])))) :=
  ⟨_, reifiesW_block (reifiesW_tee (exL 1) rfl (reifiesW_of_reifiesP (reifiesP_of_reifies
    (reifies_local _ 0 (by decide) (.int .i32) rfl)))) rfl⟩

end Silmaril.Wasm.Wax.Full.Decompile.Param
