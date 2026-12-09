module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.Reify.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamCTree
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Fold
public import Silmaril.Wasm.Wax.Full.Decompile.Param.FloatLit.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.IntOps.Defs

@[expose] public section

/-! # Proofs: reified operands, constant trees, and direct calls

* `reifies_ctree`: the single-tree facts of `ParamCTree` (`checkSeq_ccode`, `foldSeq_ccode`,
  `term_cwax`, `hasParams_cwax`) are exactly the four fields of `Reifies`.
* `reifies_bin`: an integer binary operator on two reified operands, from the operator case of
  `ParamCTree` (`checkInstr_binOp`, `assemble_bin`).
* `reifies_block` and `reifies_if`: value-typed control. Production `blockType?` gives `([], [t])`
  (`blockType_num`), and the bodies check from the empty stack in `C.withLabel [t]`
  (`body_check`). The `checkInstr` step is `checkInstr_block` / `checkInstr_if`. `Stack.body`
  folds the bodies in the same context, and conversion keeps the block or `if` inline:
  capacity 0 (block) or 1 (`if`, its condition), with no block parameters.
* `reifies_float`: a float constant is a numeric atom (`checkInstr_float`), and `Convert.floatLit`
  is the explicit `floatWax` (`floatLit_eq_floatWax`).
* `reifies_fbin`: float binary operators, as `reifies_bin` (`checkInstr_fbinOp`). Conversion keeps
  both operands inline, because float binary operators have no folding hazard.
* `reifies_fcmp`: float comparisons `[t, t] → [i32]` (`checkInstr_frelOp`), inline for the same
  reason as `reifies_fbin`.
* `reifies_icmp`, `reifies_eqz` and `reifies_select`: integer comparisons and `eqz` are numeric
  atoms with an `i32` result. The untyped `select` fails production's bottom-typed rule
  (`topSub_bot`) and then takes its operand type from the stack (`selImpl_num`). None has a
  folding hazard, so all operands stay inline.
* `reifies_funop`, `assemble_funop_inline`, `assemble_funop_foldable` and `term_funop_foldable`:
  float unary operators. `needsUnfoldable` is true, so `Convert.assemble` cuts before a
  `foldable` operand. The two `assemble` lemmas compute both outcomes.
* `assemble_cut`: production's `Convert.assemble` as the general cut `cutPre`/`cutOps`. Its
  matcher lambdas differ from the model's, so the node application is matched up to
  definitional equality. `assemble2` and `assemble1_hazard` are corollaries via `cut_two` and
  `cut_one_hazard`.
* `ReifiesP` composition: `check2`/`fold2`/`assemble2` (two operands, no hazard) and
  `check1`/`fold1`/`assemble1_hazard` (one operand, hazard) are generic in the instruction. They
  take its validator step and node equation, and compute production's cut on prefixed
  operands. `reifiesP_two` and `reifiesP_hazard` package them, and each operator is an instance.
* `reifies_call`: for operands `as`, each stage composes. Validation and the fold run the
  operands in order (`check_args`, `fold_args`), and then the `call` step:
  - validation: `checkInstr_call` pops the parameters, which are exactly the operands' types
    (`resSub_num` is reflexivity of the stack check on numeric lists), and pushes the one result;
  - fold: `Stack.step` gives arity `⟨n, 1⟩`, and `takeArgs n` takes back the `n` operand trees in
    source order (`takeArgs_map`);
  - conversion: a call has full capacity and no folding hazard, and every operand converts with
    nothing to hoist and no block parameters, so `Convert.assemble` keeps all operands inline.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ReifyP

open Silmaril.Wasm Silmaril.Wasm.Validation Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeP (padStack_zero checkInstr_binOp assemble_bin popOk_nil
  checkInstr_localGet)
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.CTreeP

theorem term_eq {t : IntType} : ∀ c : CTree t, c.term = ctermOf c
  | .param _ => rfl
  | .lit _ => rfl
  | .bin o a b => by simp only [CTree.term, ctermOf, term_eq a, term_eq b]

theorem resOk_num (Δ : TypeCtx) (nt : NumType) : resOk tyOkC Δ [Ty.num nt] = true := by
  cases nt <;> with_unfolding_all rfl

theorem localsOk_nil (C : Context) : localsOk C [] = true := rfl

theorem reifies_ctree (C : Context) (t : IntType)
    (hloc : ∀ k : Fin 2, C.locals[k.val]? = some ⟨.set, Ty.num (.int t)⟩) (c : CTree t) :
    Reifies C c.code (.int t) c.term c.wax where
  check S g rest := checkSeq_ccode C t hloc (resOk_num _ _) (localsOk_nil C) c S g rest
  fold S stk rest := by rw [term_eq]; exact foldSeq_ccode C t hloc c S stk rest
  conv tys d := by rw [term_eq]; exact term_cwax tys d t c
  noParams := hasParams_cwax c

/-! ## Operands in sequence -/

/-- The value types of the operands. -/
def tys {C : Context} (as : List (Reified C)) : List CValType := as.map fun a => Ty.num a.nt

theorem check_args (C : Context) : ∀ (as : List (Reified C)) (S : List CValType)
    (g : Option (List CValType)) (rest : List Instr),
    checkSeq atomC tyOkC C S false g (as.flatMap (·.code) ++ rest) =
      checkSeq atomC tyOkC C (S ++ tys as) false g rest
  | [], S, g, rest => by simp [tys]
  | a :: as, S, g, rest => by
    rw [List.flatMap_cons, List.append_assoc, a.ok.check, check_args C as]
    simp [tys]

theorem fold_args (C : Context) : ∀ (as : List (Reified C)) (S : List CValType)
    (stk : List Fold.Entry) (rest : List Instr),
    Fold.foldSeq Stack.oracle ⟨C, S, false⟩ stk (as.flatMap (·.code) ++ rest) =
      Fold.foldSeq Stack.oracle ⟨C, S ++ tys as, false⟩
        ((as.map (·.term)).reverse.map (·, 1) ++ stk) rest
  | [], S, stk, rest => by simp [tys]
  | a :: as, S, stk, rest => by
    rw [List.flatMap_cons, List.append_assoc, a.ok.fold, fold_args C as]
    simp [tys]

theorem takeArgs_map : ∀ (ys : List Fold.Term) (stk : List Fold.Entry),
    Fold.takeArgs ys.length (ys.map (·, 1) ++ stk) = (ys.reverse, stk)
  | [], stk => rfl
  | y :: ys, stk => by
    simp only [List.length_cons, List.map_cons, List.cons_append, Fold.takeArgs, ↓reduceIte,
      takeArgs_map ys stk, List.reverse_cons]

/-! ## The call step -/

theorem resSub_num (Δ : TypeCtx) : ∀ ts : List NumType,
    resSub Δ (ts.map (Ty.num ·)) (ts.map (Ty.num ·)) = true
  | [] => by with_unfolding_all rfl
  | nt :: ts => by
    have ih := resSub_num Δ ts
    simp only [resSub, Sub.check, Sub.checkK, Ty.toList_ofList] at ih ⊢
    simp only [List.map_cons, forall2B, ih, Bool.and_true]
    cases nt with
    | int t => cases t <;> with_unfolding_all rfl
    | float t => cases t <;> with_unfolding_all rfl

theorem topSub_num (Δ : TypeCtx) (S : List CValType) (ts : List NumType) :
    topSub Δ (S ++ ts.map (Ty.num ·)) (ts.map (Ty.num ·)) = true := by
  simp only [topSub, List.length_append, List.length_map]
  rw [show S.length + ts.length - ts.length = S.length by omega, List.drop_left' rfl]
  simp [resSub_num]

theorem checkInstr_call (C : Context) (S : List CValType) (f : FuncIdx) (d : DefType)
    (ps rs : Ty (.list .val)) (pts : List NumType)
    (hf : C.funcs[f.toNat]? = some d) (hd : funcOfDef? d = some (ps, rs))
    (hps : ps.toList = pts.map (Ty.num ·)) :
    checkInstr atomC tyOkC C (S ++ pts.map (Ty.num ·)) (.call f) =
      some (.normal pts.length [] rs.toList) := by
  simp only [checkInstr, directStep, hf, hd, stepA, hps, topSub_num, ite_true, List.length_map]

theorem check_call (C : Context) (S : List CValType) (f : FuncIdx) (d : DefType)
    (ps rs : Ty (.list .val)) (pts : List NumType) (rt : NumType)
    (hf : C.funcs[f.toNat]? = some d) (hd : funcOfDef? d = some (ps, rs))
    (hps : ps.toList = pts.map (Ty.num ·)) (hrs : rs.toList = [Ty.num rt])
    (g : Option (List CValType)) (rest : List Instr) :
    checkSeq atomC tyOkC C (S ++ pts.map (Ty.num ·)) false g (.call f :: rest) =
      checkSeq atomC tyOkC C (S ++ [Ty.num rt]) false g rest := by
  have hc := checkInstr_call C S f d ps rs pts hf hd hps
  simp only [checkSeq, padFor, Bool.false_eq_true, ↓reduceIte, padStack_zero, hc, hrs,
    localsOk_nil, resOk_num, Bool.and_self, List.length_append, List.length_map,
    Nat.add_sub_cancel, List.take_left', show C.initLocals [] = C from rfl, List.nil_append]
  rw [show pts.length - (S.length + pts.length) = 0 by omega]
  cases checkSeq atomC tyOkC C (S ++ [Ty.num rt]) false g rest <;> rfl

theorem fold_call (C : Context) (S : List CValType) (f : FuncIdx) (d : DefType)
    (ps rs : Ty (.list .val)) (pts : List NumType) (rt : NumType)
    (hf : C.funcs[f.toNat]? = some d) (hd : funcOfDef? d = some (ps, rs))
    (hps : ps.toList = pts.map (Ty.num ·)) (hrs : rs.toList = [Ty.num rt])
    (ys : List Fold.Term) (hlen : ys.length = pts.length) (stk : List Fold.Entry)
    (rest : List Instr) :
    Fold.foldSeq Stack.oracle ⟨C, S ++ pts.map (Ty.num ·), false⟩ (ys.reverse.map (·, 1) ++ stk)
        (.call f :: rest) =
      Fold.foldSeq Stack.oracle ⟨C, S ++ [Ty.num rt], false⟩
        ((.node (Fold.head (.call f)) 0 ys [], 1) :: stk) rest := by
  have hc := checkInstr_call C S f d ps rs pts hf hd hps
  have ht := takeArgs_map ys.reverse stk
  rw [List.length_reverse, List.reverse_reverse, hlen] at ht
  -- `ht : takeArgs pts.length (ys.reverse.map (·, 1) ++ stk) = (ys, stk)`
  simp only [Fold.foldSeq, Stack.oracle, Stack.step, padFor, Bool.false_eq_true, ↓reduceIte,
    padStack_zero]
  rw [hc]
  simp only [hrs, List.length_append, List.length_map, Nat.add_sub_cancel, List.take_left',
    show C.initLocals [] = C from rfl, Fold.push, List.length_cons, List.length_nil]
  rw [ht, hlen, Nat.sub_self]
  rfl

/-! ## Conversion -/

theorem terms_args {C : Context} (tys' : List Silmaril.Wasm.SubType) (d : Nat) :
    ∀ as : List (Reified C),
      Convert.terms tys' d (as.map (·.term)) = .ok (as.map fun a => ([], a.wax, []))
  | [] => rfl
  | a :: as => by
    simp only [List.map_cons, Convert.terms, a.ok.conv, terms_args tys' d as]
    rfl

theorem assemble_call {C : Context} (tys' : List Silmaril.Wasm.SubType) (d : Nat)
    (f : FuncIdx) (as : List (Reified C)) :
    Convert.assemble tys' d (.call f) 0 (as.map fun a => ([], a.wax, [])) [] =
      .ok ([], reifiedCallWax f as, []) := by
  have hpre : ((as.map fun a => (([] : List (Wax.Full.Instr Wax.Full.Loc)), a.wax, ([] : List Nat))).zipIdx.filter
      fun ((p, _, _), _) => !p.isEmpty) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    obtain ⟨⟨p, e, u⟩, i⟩ := x
    have := List.fst_mem_of_mem_zipIdx hx
    simp only [List.mem_map] at this
    obtain ⟨a, _, ha⟩ := this
    cases ha
    simp
  have hblk : ((as.map fun a => (([] : List (Wax.Full.Instr Wax.Full.Loc)), a.wax, ([] : List Nat))).zipIdx.filter
      fun ((_, e, _), _) => Convert.hasParams e) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    obtain ⟨⟨p, e, u⟩, i⟩ := x
    have := List.fst_mem_of_mem_zipIdx hx
    simp only [List.mem_map] at this
    obtain ⟨a, _, ha⟩ := this
    cases ha
    simp [a.ok.noParams]
  have hlab : (as.map fun a => (([] : List (Wax.Full.Instr Wax.Full.Loc)), a.wax, ([] : List Nat))).flatMap
      (·.2.2) = [] := by
    simp
  have hhead : ((as.map fun a => (([] : List (Wax.Full.Instr Wax.Full.Loc)), a.wax, ([] : List Nat))).head?.map
      (·.1)).getD [] = [] := by
    cases as <;> rfl
  simp only [Convert.assemble, Convert.capacity, Convert.needsUnfoldable, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte, hpre, hblk, List.getLast?_nil, Option.map_none,
    Option.getD_none, Nat.zero_add, Nat.sub_self, Nat.min_self, Nat.max_self, List.take_zero,
    List.drop_zero, List.flatMap_nil, List.nil_append, hhead, List.length_nil,
    List.replicate_zero, List.map_map]
  simp only [Convert.node, bind, Except.bind, pure, Except.pure, hlab, List.append_nil]
  rfl

theorem reifies_call (C : Context) (f : FuncIdx) (d : DefType) (ps rs : Ty (.list .val))
    (rt : NumType) (hf : C.funcs[f.toNat]? = some d) (hd : funcOfDef? d = some (ps, rs))
    (as : List (Reified C)) (hps : ps.toList = as.map fun a => Ty.num a.nt)
    (hrs : rs.toList = [Ty.num rt]) :
    Reifies C (callCode f as) rt (callTerm f as) (reifiedCallWax f as) where
  check S g rest := by
    have hps' : ps.toList = (as.map (·.nt)).map (Ty.num ·) := by rw [hps, List.map_map]; rfl
    have htys : tys as = (as.map (·.nt)).map (Ty.num ·) := by simp [tys, List.map_map]
    rw [callCode, List.append_assoc, check_args, htys, List.singleton_append,
      check_call C S f d ps rs _ rt hf hd hps' hrs]
  fold S stk rest := by
    have hps' : ps.toList = (as.map (·.nt)).map (Ty.num ·) := by rw [hps, List.map_map]; rfl
    have htys : tys as = (as.map (·.nt)).map (Ty.num ·) := by simp [tys, List.map_map]
    rw [callCode, List.append_assoc, fold_args, htys, List.singleton_append,
      fold_call C S f d ps rs _ rt hf hd hps' hrs (as.map (·.term)) (by simp) stk rest]
    rfl
  conv tys' d' := by
    simp only [callTerm, Convert.term, terms_args, Convert.forests, bind, Except.bind, pure,
      Except.pure]
    exact assemble_call tys' d' f as
  noParams := rfl

/-! ## Binary operators on reified operands -/

theorem reifies_bin {C : Context} {t : IntType} (o : IntBinOp) {ca cb : List Instr}
    {xa xb : Fold.Term} {wa wb : Wax.Full.Instr Wax.Full.Loc}
    (ha : Reifies C ca (.int t) xa wa) (hb : Reifies C cb (.int t) xb wb) :
    Reifies C (ca ++ cb ++ [.intBinOp t o]) (.int t) (.node (Fold.head (.intBinOp t o)) 0 [xa, xb] [])
      (binBody o wa wb) where
  check S g rest := by
    simp only [List.append_assoc]
    rw [ha.check, hb.check]
    simp only [checkSeq, padFor, Bool.false_eq_true, ↓reduceIte,
      padStack_zero, List.append_assoc, List.cons_append, List.nil_append]
    rw [checkInstr_binOp C S t o]
    simp only [localsOk_nil, resOk_num, Bool.and_self, ↓reduceIte]
    have hs : List.take ((S ++ [Ty.num (.int t), Ty.num (.int t)]).length - 2)
        (S ++ [Ty.num (.int t), Ty.num (.int t)]) = S := by simp
    rw [show C.initLocals [] = C from rfl, hs]
    have h2 : 2 - (S ++ [Ty.num (.int t), Ty.num (.int t)]).length = 0 := by simp
    rw [h2]
    cases checkSeq atomC tyOkC C (S ++ [Ty.num (.int t)]) false g rest with
    | none => rfl
    | some r => obtain ⟨a, b, c⟩ := r; simp
  fold S stk rest := by
    simp only [List.append_assoc]
    rw [ha.fold, hb.fold]
    have hc := checkInstr_binOp C S t o
    simp only [Fold.foldSeq, Stack.oracle, Stack.step, padFor,
      Bool.false_eq_true, ↓reduceIte, padStack_zero, List.append_assoc, List.cons_append,
      List.nil_append, hc]
    have hs : List.take ((S ++ [Ty.num (.int t), Ty.num (.int t)]).length - 2)
        (S ++ [Ty.num (.int t), Ty.num (.int t)]) = S := by simp
    simp only [List.length_cons, List.length_nil, hs, show C.initLocals [] = C from rfl]
    rfl
  conv tys' d := by
    simp only [Convert.term, Convert.terms, Convert.forests, ha.conv, hb.conv]
    simp only [bind, Except.bind, pure, Except.pure]
    exact assemble_bin tys' d t o _ _ ha.noParams hb.noParams
  noParams := by cases o <;> rfl

/-! ## Locals of any numeric type -/

theorem reifies_local (C : Context) (k : Nat) (hk : k < 2 ^ 32) (nt : NumType)
    (h : C.locals[k]? = some ⟨.set, Ty.num nt⟩) :
    Reifies C [.localGet ⟨⟨k, hk⟩⟩] nt (.node (Fold.head (.localGet ⟨⟨k, hk⟩⟩)) 0 [] [])
      (Convert.mk (.get (Convert.ident (Convert.localName k)))) where
  check S g rest := by
    simp only [List.singleton_append, checkSeq, padFor, Bool.false_eq_true,
      ↓reduceIte, padStack_zero]
    rw [checkInstr_localGet C S ⟨⟨k, hk⟩⟩ _ h]
    simp only [localsOk_nil, resOk_num, Bool.and_self, ↓reduceIte, Nat.sub_zero, List.take_length]
    rw [show C.initLocals [] = C from rfl]
    cases checkSeq atomC tyOkC C (S ++ [Ty.num nt]) false g rest with
    | none => rfl
    | some r => obtain ⟨a, b, c⟩ := r; simp
  fold S stk rest := by
    have hc := checkInstr_localGet C S ⟨⟨k, hk⟩⟩ _ h
    simp only [List.singleton_append, Fold.foldSeq, Stack.oracle, Stack.step, padFor,
      Bool.false_eq_true, ↓reduceIte, padStack_zero, hc, Nat.sub_zero, List.take_length,
      show C.initLocals [] = C from rfl]
    rfl
  conv tys' d := rfl
  noParams := rfl

/-! ## Integer constants -/

theorem reifies_int (C : Context) (t : IntType) (b : BitVec t.width) :
    Reifies C [.intConst t b] (.int t) (.node (Fold.head (.intConst t b)) 0 [] []) (litWax t b) where
  check S g rest := by
    simp only [List.singleton_append, checkSeq, padFor, Bool.false_eq_true,
      ↓reduceIte, padStack_zero]
    rw [checkInstr_const C S t b]
    simp only [localsOk_nil, resOk_num, Bool.and_self, ↓reduceIte, Nat.sub_zero, List.take_length]
    rw [show C.initLocals [] = C from rfl]
    cases checkSeq atomC tyOkC C (S ++ [Ty.num (.int t)]) false g rest with
    | none => rfl
    | some r => obtain ⟨a, b, c⟩ := r; simp
  fold S stk rest := by
    have hc := checkInstr_const C S t b
    simp only [List.singleton_append, Fold.foldSeq, Stack.oracle, Stack.step, padFor,
      Bool.false_eq_true, ↓reduceIte, padStack_zero, hc, Nat.sub_zero, List.take_length,
      show C.initLocals [] = C from rfl]
    rfl
  conv tys' d := term_cwax tys' d t (.lit b)
  noParams := hasParams_litWax t b

theorem fold_body {C : Context} {code : List Instr} {nt : NumType} {x : Fold.Term}
    {w : Wax.Full.Instr Wax.Full.Loc} (h : Reifies C code nt x w) :
    Fold.foldSeq Stack.oracle ⟨C, [], false⟩ [] code = [(x, 1)] := by
  have := h.fold [] [] []
  rw [List.append_nil] at this
  rw [this]; rfl

theorem forest_body {C : Context} {code : List Instr} {nt : NumType} {x : Fold.Term}
    {w : Wax.Full.Instr Wax.Full.Loc} (h : Reifies C code nt x w)
    (tys' : List Silmaril.Wasm.SubType) (d : Nat) :
    Convert.forest tys' d [x] = .ok ([w], []) := by
  simp only [Convert.forest, Convert.terms, h.conv]
  rfl

/-! ## Value-typed blocks -/

theorem closeVal_num (C : Context) (t : NumType) : C.closeVal (.num t) = Ty.num t := by
  cases t with
  | int t => cases t <;> rfl
  | float t => cases t <;> rfl

theorem blockType_num (C : Context) (t : NumType) :
    CheckInstrs.blockType? tyOkC C (.value (.num t)) = some ([], [Ty.num t]) := by
  simp only [CheckInstrs.blockType?, closeVal_num]
  have : tyOkC C.toTypeCtx (Ty.num t) = true := by
    cases t with
    | int t => cases t <;> rfl
    | float t => cases t <;> rfl
  simp [this]

/-- A reified body checks against its own result type from the empty stack. -/
theorem body_check {C : Context} {code : List Instr} {t : NumType} {x : Fold.Term}
    {w : Wax.Full.Instr Wax.Full.Loc} (h : Reifies C code t x w) :
    checkSeq atomC tyOkC C [] false (some [Ty.num t]) code = some ([Ty.num t], [], 0) := by
  have hc := h.check [] (some [Ty.num t]) []
  rw [List.append_nil] at hc
  rw [hc]
  simp only [List.nil_append, checkSeq, endPad, Bool.false_eq_true, ↓reduceIte,
    List.replicate_zero, resOk_num, Bool.and_true]
  have hs : resSub C.toTypeCtx [Ty.num t] [Ty.num t] = true := resSub_num _ [t]
  simp [hs]

theorem checkInstr_block (C : Context) (S : List CValType) {code : List Instr} {t : NumType}
    {x : Fold.Term} {w : Wax.Full.Instr Wax.Full.Loc}
    (h : Reifies (C.withLabel [Ty.num t]) code t x w) :
    checkInstr atomC tyOkC C S (.block (.value (.num t)) code) = some (.normal 0 [] [Ty.num t]) := by
  have hr : resOk tyOkC C.toTypeCtx [] = true := rfl
  simp only [checkInstr, blockType_num, hr, resOk_num, Bool.and_self, ↓reduceIte, body_check h,
    localsOk_nil, stepA]
  have : topSub C.toTypeCtx S [] = true := by
    simp [topSub, resSub]; with_unfolding_all rfl
  simp [this]

theorem reifies_block {C : Context} {code : List Instr} {t : NumType} {x : Fold.Term}
    {w : Wax.Full.Instr Wax.Full.Loc} (h : Reifies (C.withLabel [Ty.num t]) code t x w) :
    Reifies C [.block (.value (.num t)) code] t
      (.node (Fold.head (.block (.value (.num t)) code)) 0 [] [[x]])
      (Convert.mk (.block none ⟨[], [Convert.numType t]⟩ (Convert.L [w]))) where
  check S g rest := by
    simp only [List.singleton_append, checkSeq, padFor, Bool.false_eq_true, ↓reduceIte,
      padStack_zero]
    rw [checkInstr_block C S h]
    simp only [localsOk_nil, resOk_num, Bool.and_self, ↓reduceIte, Nat.sub_zero, List.take_length]
    rw [show C.initLocals [] = C from rfl]
    cases checkSeq atomC tyOkC C (S ++ [Ty.num t]) false g rest with
    | none => rfl
    | some r => obtain ⟨a, b, c⟩ := r; simp
  fold S stk rest := by
    have hc := checkInstr_block C S h
    have hb := fold_body h
    simp only [Stack.oracle] at hb
    simp only [List.singleton_append, Fold.foldSeq, Stack.oracle, Stack.step, padFor,
      Bool.false_eq_true, ↓reduceIte, padStack_zero, hc, Nat.sub_zero, List.take_length,
      show C.initLocals [] = C from rfl, Fold.foldBodies, Stack.body, blockType_num, hb]
    rfl
  conv tys' d := by
    simp only [Convert.term, Convert.terms, Convert.forests, h.conv]
    rfl
  noParams := rfl

/-! ## Value-typed `if` -/

theorem checkInstr_if (C : Context) (S : List CValType) {ct ce : List Instr} {t : NumType}
    {xt xe : Fold.Term} {wt we : Wax.Full.Instr Wax.Full.Loc}
    (ht : Reifies (C.withLabel [Ty.num t]) ct t xt wt)
    (he : Reifies (C.withLabel [Ty.num t]) ce t xe we) :
    checkInstr atomC tyOkC C (S ++ [Ty.num (.int .i32)]) (.if_ (.value (.num t)) ct ce) =
      some (.normal 1 [] [Ty.num t]) := by
  have hr : resOk tyOkC C.toTypeCtx [] = true := rfl
  simp only [checkInstr, blockType_num, hr, resOk_num, Bool.and_self, ↓reduceIte, body_check ht,
    body_check he, localsOk_nil, stepA, List.nil_append]
  have h' : topSub C.toTypeCtx (S ++ [Ty.num (.int .i32)]) [Ty.i32] = true :=
    topSub_num C.toTypeCtx S [.int .i32]
  simp [h']

theorem reifies_if {C : Context} {cc ct ce : List Instr} {t : NumType} {xc xt xe : Fold.Term}
    {wc wt we : Wax.Full.Instr Wax.Full.Loc} (hc : Reifies C cc (.int .i32) xc wc)
    (ht : Reifies (C.withLabel [Ty.num t]) ct t xt wt)
    (he : Reifies (C.withLabel [Ty.num t]) ce t xe we) :
    Reifies C (cc ++ [.if_ (.value (.num t)) ct ce]) t
      (.node (Fold.head (.if_ (.value (.num t)) ct ce)) 0 [xc] [[xt], [xe]])
      (Convert.mk (.if_ none ⟨[], [Convert.numType t]⟩ wc (Convert.L [wt])
        (some (Convert.L [we])))) where
  check S g rest := by
    rw [List.append_assoc, hc.check]
    simp only [List.singleton_append, checkSeq, padFor, Bool.false_eq_true, ↓reduceIte,
      padStack_zero]
    rw [checkInstr_if C S ht he]
    simp only [localsOk_nil, resOk_num, Bool.and_self, ↓reduceIte, List.length_append,
      List.length_cons, List.length_nil, Nat.add_sub_cancel, List.take_left']
    rw [show C.initLocals [] = C from rfl, show 1 - (S.length + (0 + 1)) = 0 by omega]
    cases checkSeq atomC tyOkC C (S ++ [Ty.num t]) false g rest with
    | none => rfl
    | some r => obtain ⟨a, b, c⟩ := r; simp
  fold S stk rest := by
    rw [List.append_assoc, hc.fold]
    have hi := checkInstr_if C S ht he
    have hbt := fold_body ht
    have hbe := fold_body he
    simp only [Stack.oracle] at hbt hbe
    simp only [List.singleton_append, Fold.foldSeq, Stack.oracle, Stack.step, padFor,
      Bool.false_eq_true, ↓reduceIte, padStack_zero, hi, List.length_append, List.length_cons,
      List.length_nil, Nat.add_sub_cancel, List.take_left', show C.initLocals [] = C from rfl,
      Fold.foldBodies, Stack.body, blockType_num, hbt, hbe]
    rfl
  conv tys' d := by
    have hh : Fold.head (.if_ (.value (.num t)) ct ce) = .if_ (.value (.num t)) [] [] := rfl
    simp only [Convert.term, Convert.terms, Convert.forests, hc.conv, ht.conv, he.conv, hh]
    simp [bind, Except.bind, pure, Except.pure, Convert.assemble, Convert.capacity,
      Convert.needsUnfoldable, hc.noParams]
    rfl
  noParams := rfl

/-! ## Float constants -/

theorem floatLit_eq_floatWax : ∀ (t : FloatType) (b : BitVec t.width),
    Convert.floatLit t b = floatWax t b
  | .f32, b => by
    simp only [Convert.floatLit, floatWax, ascribed, signed, floatNeg, floatMag]
    by_cases h : (b.toNat / 2 ^ (8 + 23) % 2 == 1) = true <;> simp
  | .f64, b => by
    simp only [Convert.floatLit, floatWax, signed, floatNeg, floatMag]
    by_cases h : (b.toNat / 2 ^ (11 + 52) % 2 == 1) = true <;> simp

theorem checkInstr_float (C : Context) (S : List CValType) (t : FloatType) (b : BitVec t.width) :
    checkInstr atomC tyOkC C S (.floatConst t b) = some (.normal 0 [] [Ty.num (.float t)]) := by
  have hp : parametricCheck? (@tyOkC C.toTypeCtx) C S (.floatConst t b) = none := rfl
  simp only [checkInstr, directStep, atomC, atomicA?, hp, numericCheck?, numericType?,
    Option.bind_some, finishCheck, popOk_nil]
  rfl

theorem hasParams_floatWax (t : FloatType) (b : BitVec t.width) :
    Convert.hasParams (floatWax t b) = false := by
  cases t <;> simp only [floatWax, ascribed, signed] <;> split <;> rfl

theorem reifies_float (C : Context) (t : FloatType) (b : BitVec t.width) :
    Reifies C [.floatConst t b] (.float t) (.node (Fold.head (.floatConst t b)) 0 [] [])
      (floatWax t b) where
  check S g rest := by
    simp only [List.singleton_append, checkSeq, padFor, Bool.false_eq_true,
      ↓reduceIte, padStack_zero]
    rw [checkInstr_float C S t b]
    simp only [localsOk_nil, resOk_num, Bool.and_self, ↓reduceIte, Nat.sub_zero, List.take_length]
    rw [show C.initLocals [] = C from rfl]
    cases checkSeq atomC tyOkC C (S ++ [Ty.num (.float t)]) false g rest with
    | none => rfl
    | some r => obtain ⟨a, b, c⟩ := r; simp
  fold S stk rest := by
    have hc := checkInstr_float C S t b
    simp only [List.singleton_append, Fold.foldSeq, Stack.oracle, Stack.step, padFor,
      Bool.false_eq_true, ↓reduceIte, padStack_zero, hc, Nat.sub_zero, List.take_length,
      show C.initLocals [] = C from rfl]
    rfl
  conv tys' d := by
    rw [← floatLit_eq_floatWax]
    rfl
  noParams := hasParams_floatWax t b

/-! ## Float binary operators -/

theorem popOk_ftwo (Δ : TypeCtx) (S : List CValType) (t : FloatType) :
    popOk Δ (S ++ [Ty.num (.float t), Ty.num (.float t)]) [Ty.num (.float t), Ty.num (.float t)] =
      true := by
  unfold popOk
  simp only [List.length_cons, List.length_nil, List.length_append]
  cases t <;> simp <;> with_unfolding_all rfl

theorem checkInstr_fbinOp (C : Context) (S : List CValType) (t : FloatType) (o : FloatBinOp) :
    checkInstr atomC tyOkC C (S ++ [Ty.num (.float t), Ty.num (.float t)]) (.floatBinOp t o) =
      some (.normal 2 [] [Ty.num (.float t)]) := by
  have hp : parametricCheck? (@tyOkC C.toTypeCtx) C
      (S ++ [Ty.num (.float t), Ty.num (.float t)]) (.floatBinOp t o) = none := rfl
  simp only [checkInstr, directStep, atomC, atomicA?, hp, numericCheck?, numericType?,
    Option.bind_some, finishCheck, popOk_ftwo]
  rfl

theorem reifies_fbin {C : Context} {t : FloatType} (o : FloatBinOp) {ca cb : List Instr}
    {xa xb : Fold.Term} {wa wb : Wax.Full.Instr Wax.Full.Loc}
    (ha : Reifies C ca (.float t) xa wa) (hb : Reifies C cb (.float t) xb wb) :
    Reifies C (ca ++ cb ++ [.floatBinOp t o]) (.float t)
      (.node (Fold.head (.floatBinOp t o)) 0 [xa, xb] []) (fbinWax o wa wb) where
  check S g rest := by
    simp only [List.append_assoc]
    rw [ha.check, hb.check]
    simp only [checkSeq, padFor, Bool.false_eq_true, ↓reduceIte,
      padStack_zero, List.append_assoc, List.cons_append, List.nil_append]
    rw [checkInstr_fbinOp C S t o]
    simp only [localsOk_nil, resOk_num, Bool.and_self, ↓reduceIte]
    have hs : List.take ((S ++ [Ty.num (.float t), Ty.num (.float t)]).length - 2)
        (S ++ [Ty.num (.float t), Ty.num (.float t)]) = S := by simp
    rw [show C.initLocals [] = C from rfl, hs]
    have h2 : 2 - (S ++ [Ty.num (.float t), Ty.num (.float t)]).length = 0 := by simp
    rw [h2]
    cases checkSeq atomC tyOkC C (S ++ [Ty.num (.float t)]) false g rest with
    | none => rfl
    | some r => obtain ⟨a, b, c⟩ := r; simp
  fold S stk rest := by
    simp only [List.append_assoc]
    rw [ha.fold, hb.fold]
    have hc := checkInstr_fbinOp C S t o
    simp only [Fold.foldSeq, Stack.oracle, Stack.step, padFor,
      Bool.false_eq_true, ↓reduceIte, padStack_zero, List.append_assoc, List.cons_append,
      List.nil_append, hc]
    have hs : List.take ((S ++ [Ty.num (.float t), Ty.num (.float t)]).length - 2)
        (S ++ [Ty.num (.float t), Ty.num (.float t)]) = S := by simp
    simp only [List.length_cons, List.length_nil, hs, show C.initLocals [] = C from rfl]
    rfl
  conv tys' d := by
    simp only [Convert.term, Convert.terms, Convert.forests, ha.conv, hb.conv]
    simp only [bind, Except.bind, pure, Except.pure, Convert.assemble, Convert.capacity]
    simp [Convert.needsUnfoldable, ha.noParams, hb.noParams]
    cases o <;> rfl
  noParams := by cases o <;> rfl

/-! ## Float comparisons -/

theorem fcmpOp_eq (o : FloatRelOp) : Convert.floatRelOp o = fcmpOp o := by cases o <;> rfl

theorem checkInstr_frelOp (C : Context) (S : List CValType) (t : FloatType) (o : FloatRelOp) :
    checkInstr atomC tyOkC C (S ++ [Ty.num (.float t), Ty.num (.float t)]) (.floatRelOp t o) =
      some (.normal 2 [] [Ty.num (.int .i32)]) := by
  have hp : parametricCheck? (@tyOkC C.toTypeCtx) C
      (S ++ [Ty.num (.float t), Ty.num (.float t)]) (.floatRelOp t o) = none := rfl
  simp only [checkInstr, directStep, atomC, atomicA?, hp, numericCheck?, numericType?,
    Option.bind_some, finishCheck, popOk_ftwo]
  rfl

theorem reifies_fcmp {C : Context} {t : FloatType} (o : FloatRelOp) {ca cb : List Instr}
    {xa xb : Fold.Term} {wa wb : Wax.Full.Instr Wax.Full.Loc}
    (ha : Reifies C ca (.float t) xa wa) (hb : Reifies C cb (.float t) xb wb) :
    Reifies C (ca ++ cb ++ [.floatRelOp t o]) (.int .i32)
      (.node (Fold.head (.floatRelOp t o)) 0 [xa, xb] []) (fcmpWax o wa wb) where
  check S g rest := by
    simp only [List.append_assoc]
    rw [ha.check, hb.check]
    simp only [checkSeq, padFor, Bool.false_eq_true, ↓reduceIte,
      padStack_zero, List.append_assoc, List.cons_append, List.nil_append]
    rw [checkInstr_frelOp C S t o]
    simp only [localsOk_nil, resOk_num, Bool.and_self, ↓reduceIte]
    have hs : List.take ((S ++ [Ty.num (.float t), Ty.num (.float t)]).length - 2)
        (S ++ [Ty.num (.float t), Ty.num (.float t)]) = S := by simp
    rw [show C.initLocals [] = C from rfl, hs]
    have h2 : 2 - (S ++ [Ty.num (.float t), Ty.num (.float t)]).length = 0 := by simp
    rw [h2]
    cases checkSeq atomC tyOkC C (S ++ [Ty.num (.int .i32)]) false g rest with
    | none => rfl
    | some r => obtain ⟨a, b, c⟩ := r; simp
  fold S stk rest := by
    simp only [List.append_assoc]
    rw [ha.fold, hb.fold]
    have hc := checkInstr_frelOp C S t o
    simp only [Fold.foldSeq, Stack.oracle, Stack.step, padFor,
      Bool.false_eq_true, ↓reduceIte, padStack_zero, List.append_assoc, List.cons_append,
      List.nil_append, hc]
    have hs : List.take ((S ++ [Ty.num (.float t), Ty.num (.float t)]).length - 2)
        (S ++ [Ty.num (.float t), Ty.num (.float t)]) = S := by simp
    simp only [List.length_cons, List.length_nil, hs, show C.initLocals [] = C from rfl]
    rfl
  conv tys' d := by
    simp only [Convert.term, Convert.terms, Convert.forests, ha.conv, hb.conv]
    simp only [bind, Except.bind, pure, Except.pure, Convert.assemble, Convert.capacity]
    simp [Convert.needsUnfoldable, ha.noParams, hb.noParams]
    simp only [Convert.node, fcmpWax, fcmpOp_eq]
    rfl
  noParams := rfl

/-! ## Integer comparisons, `eqz` and `select` -/

theorem icmpOp_eq (o : IntRelOp) : Convert.intRelOp o = icmpOp o := by
  cases o <;> (try rename_i s; cases s) <;> rfl

theorem checkInstr_irelOp (C : Context) (S : List CValType) (t : IntType) (o : IntRelOp) :
    checkInstr atomC tyOkC C (S ++ [Ty.num (.int t), Ty.num (.int t)]) (.intRelOp t o) =
      some (.normal 2 [] [Ty.num (.int .i32)]) := by
  have hp : parametricCheck? (@tyOkC C.toTypeCtx) C
      (S ++ [Ty.num (.int t), Ty.num (.int t)]) (.intRelOp t o) = none := rfl
  simp only [checkInstr, directStep, atomC, atomicA?, hp, numericCheck?, numericType?,
    Option.bind_some, finishCheck, Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeP.popOk_two]
  rfl

theorem reifies_icmp {C : Context} {t : IntType} (o : IntRelOp) {ca cb : List Instr}
    {xa xb : Fold.Term} {wa wb : Wax.Full.Instr Wax.Full.Loc}
    (ha : Reifies C ca (.int t) xa wa) (hb : Reifies C cb (.int t) xb wb) :
    Reifies C (ca ++ cb ++ [.intRelOp t o]) (.int .i32)
      (.node (Fold.head (.intRelOp t o)) 0 [xa, xb] []) (icmpWax o wa wb) where
  check S g rest := by
    simp only [List.append_assoc]
    rw [ha.check, hb.check]
    simp only [checkSeq, padFor, Bool.false_eq_true, ↓reduceIte,
      padStack_zero, List.append_assoc, List.cons_append, List.nil_append]
    rw [checkInstr_irelOp C S t o]
    simp only [localsOk_nil, resOk_num, Bool.and_self, ↓reduceIte]
    have hs : List.take ((S ++ [Ty.num (.int t), Ty.num (.int t)]).length - 2)
        (S ++ [Ty.num (.int t), Ty.num (.int t)]) = S := by simp
    rw [show C.initLocals [] = C from rfl, hs]
    have h2 : 2 - (S ++ [Ty.num (.int t), Ty.num (.int t)]).length = 0 := by simp
    rw [h2]
    cases checkSeq atomC tyOkC C (S ++ [Ty.num (.int .i32)]) false g rest with
    | none => rfl
    | some r => obtain ⟨a, b, c⟩ := r; simp
  fold S stk rest := by
    simp only [List.append_assoc]
    rw [ha.fold, hb.fold]
    have hc := checkInstr_irelOp C S t o
    simp only [Fold.foldSeq, Stack.oracle, Stack.step, padFor,
      Bool.false_eq_true, ↓reduceIte, padStack_zero, List.append_assoc, List.cons_append,
      List.nil_append, hc]
    have hs : List.take ((S ++ [Ty.num (.int t), Ty.num (.int t)]).length - 2)
        (S ++ [Ty.num (.int t), Ty.num (.int t)]) = S := by simp
    simp only [List.length_cons, List.length_nil, hs, show C.initLocals [] = C from rfl]
    rfl
  conv tys' d := by
    simp only [Convert.term, Convert.terms, Convert.forests, ha.conv, hb.conv]
    simp only [bind, Except.bind, pure, Except.pure, Convert.assemble, Convert.capacity]
    simp [Convert.needsUnfoldable, ha.noParams, hb.noParams]
    simp only [Convert.node, icmpWax, icmpOp_eq]
    rfl
  noParams := rfl

theorem checkInstr_eqz (C : Context) (S : List CValType) (t : IntType) :
    checkInstr atomC tyOkC C (S ++ [Ty.num (.int t)]) (.intTestOp t .eqz) =
      some (.normal 1 [] [Ty.num (.int .i32)]) := by
  have hp : parametricCheck? (@tyOkC C.toTypeCtx) C (S ++ [Ty.num (.int t)])
      (.intTestOp t .eqz) = none := rfl
  have hpop : popOk C.toTypeCtx (S ++ [Ty.num (.int t)]) [Ty.num (.int t)] = true := by
    unfold popOk
    simp only [List.length_cons, List.length_nil, List.length_append]
    cases t <;> simp <;> with_unfolding_all rfl
  simp only [checkInstr, directStep, atomC, atomicA?, hp, numericCheck?, numericType?,
    Option.bind_some, finishCheck, hpop]
  rfl

theorem reifies_eqz {C : Context} {t : IntType} {ca : List Instr} {xa : Fold.Term}
    {wa : Wax.Full.Instr Wax.Full.Loc} (ha : Reifies C ca (.int t) xa wa) :
    Reifies C (ca ++ [.intTestOp t .eqz]) (.int .i32)
      (.node (Fold.head (.intTestOp t .eqz)) 0 [xa] []) (eqzWax wa) where
  check S g rest := by
    rw [List.append_assoc, ha.check]
    simp only [List.singleton_append, checkSeq, padFor, Bool.false_eq_true, ↓reduceIte,
      padStack_zero]
    rw [checkInstr_eqz C S t]
    simp only [localsOk_nil, resOk_num, Bool.and_self, ↓reduceIte, List.length_append,
      List.length_cons, List.length_nil, Nat.add_sub_cancel, List.take_left']
    rw [show C.initLocals [] = C from rfl, show 1 - (S.length + (0 + 1)) = 0 by omega]
    cases checkSeq atomC tyOkC C (S ++ [Ty.num (.int .i32)]) false g rest with
    | none => rfl
    | some r => obtain ⟨a, b, c⟩ := r; simp
  fold S stk rest := by
    rw [List.append_assoc, ha.fold]
    have hc := checkInstr_eqz C S t
    simp only [List.singleton_append, Fold.foldSeq, Stack.oracle, Stack.step, padFor,
      Bool.false_eq_true, ↓reduceIte, padStack_zero, hc, List.length_append, List.length_cons,
      List.length_nil, Nat.add_sub_cancel, List.take_left', show C.initLocals [] = C from rfl]
    rfl
  conv tys' d := by
    simp only [Convert.term, Convert.terms, Convert.forests, ha.conv]
    simp only [bind, Except.bind, pure, Except.pure, Convert.assemble, Convert.capacity]
    simp [Convert.needsUnfoldable, ha.noParams]
    rfl
  noParams := rfl

theorem selImpl_num (S : List CValType) (nt : NumType) :
    selectImplType? (S ++ [Ty.num nt, Ty.num nt, Ty.num (.int .i32)]) = some (Ty.num nt) := by
  simp only [selectImplType?, List.reverse_append, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append]
  cases nt with
  | int t => cases t <;> rfl
  | float t => cases t <;> rfl

theorem popOk_sel (Δ : TypeCtx) (S : List CValType) (nt : NumType) :
    popOk Δ (S ++ [Ty.num nt, Ty.num nt, Ty.num (.int .i32)])
      [Ty.num nt, Ty.num nt, Ty.num (.int .i32)] = true := by
  unfold popOk
  simp only [List.length_cons, List.length_nil, List.length_append]
  cases nt with
  | int t => cases t <;> simp <;> with_unfolding_all rfl
  | float t => cases t <;> simp <;> with_unfolding_all rfl

theorem topSub_bot (Δ : TypeCtx) (S : List CValType) (nt : NumType) :
    topSub Δ (S ++ [Ty.num nt, Ty.num nt, Ty.num (.int .i32)]) [.botv, .botv, .i32] = false := by
  simp only [topSub, List.length_cons, List.length_nil, List.length_append]
  rw [show S.length + 3 - 3 = S.length by omega, List.drop_left' rfl]
  cases nt with
  | int t => cases t <;> simp <;> with_unfolding_all rfl
  | float t => cases t <;> simp <;> with_unfolding_all rfl

theorem checkInstr_select (C : Context) (S : List CValType) (nt : NumType) :
    checkInstr atomC tyOkC C (S ++ [Ty.num nt, Ty.num nt, Ty.num (.int .i32)]) (.select none) =
      some (.normal 3 [] [Ty.num nt]) := by
  have hp : popOk C.toTypeCtx (S ++ [Ty.num nt, Ty.num nt, Ty.num (.int .i32)])
      [Ty.num nt, Ty.num nt, Ty.i32] = true := popOk_sel C.toTypeCtx S nt
  simp only [checkInstr, stepA, topSub_bot, Bool.false_eq_true, ↓reduceIte, directStep, atomC,
    atomicA?, parametricCheck?, parametricType?, selImpl_num, Option.bind_some, finishCheck, hp]
  rfl

theorem reifies_select {C : Context} {nt : NumType} {ca cb cc : List Instr}
    {xa xb xc : Fold.Term} {wa wb wc : Wax.Full.Instr Wax.Full.Loc}
    (ha : Reifies C ca nt xa wa) (hb : Reifies C cb nt xb wb)
    (hc : Reifies C cc (.int .i32) xc wc) :
    Reifies C (ca ++ cb ++ cc ++ [.select none]) nt
      (.node (Fold.head (.select none)) 0 [xa, xb, xc] []) (selectWax wc wa wb) where
  check S g rest := by
    simp only [List.append_assoc]
    rw [ha.check, hb.check, hc.check]
    simp only [checkSeq, padFor, Bool.false_eq_true, ↓reduceIte,
      padStack_zero, List.append_assoc, List.cons_append, List.nil_append]
    rw [checkInstr_select C S nt]
    simp only [localsOk_nil, resOk_num, Bool.and_self, ↓reduceIte]
    have hs : List.take ((S ++ [Ty.num nt, Ty.num nt, Ty.num (.int .i32)]).length - 3)
        (S ++ [Ty.num nt, Ty.num nt, Ty.num (.int .i32)]) = S := by simp
    rw [show C.initLocals [] = C from rfl, hs]
    have h3 : 3 - (S ++ [Ty.num nt, Ty.num nt, Ty.num (.int .i32)]).length = 0 := by simp
    rw [h3]
    cases checkSeq atomC tyOkC C (S ++ [Ty.num nt]) false g rest with
    | none => rfl
    | some r => obtain ⟨a, b, c⟩ := r; simp
  fold S stk rest := by
    simp only [List.append_assoc]
    rw [ha.fold, hb.fold, hc.fold]
    have hi := checkInstr_select C S nt
    simp only [Fold.foldSeq, Stack.oracle, Stack.step, padFor,
      Bool.false_eq_true, ↓reduceIte, padStack_zero, List.append_assoc, List.cons_append,
      List.nil_append, hi]
    have hs : List.take ((S ++ [Ty.num nt, Ty.num nt, Ty.num (.int .i32)]).length - 3)
        (S ++ [Ty.num nt, Ty.num nt, Ty.num (.int .i32)]) = S := by simp
    simp only [List.length_cons, List.length_nil, hs, show C.initLocals [] = C from rfl]
    rfl
  conv tys' d := by
    simp only [Convert.term, Convert.terms, Convert.forests, ha.conv, hb.conv, hc.conv]
    simp only [bind, Except.bind, pure, Except.pure, Convert.assemble, Convert.capacity]
    simp [Convert.needsUnfoldable, ha.noParams, hb.noParams, hc.noParams]
    rfl
  noParams := rfl

/-! ## Float unary operators and the folding hazard -/

theorem popOk_fone (Δ : TypeCtx) (S : List CValType) (t : FloatType) :
    popOk Δ (S ++ [Ty.num (.float t)]) [Ty.num (.float t)] = true := by
  unfold popOk
  simp only [List.length_cons, List.length_nil, List.length_append]
  cases t <;> simp <;> with_unfolding_all rfl

theorem checkInstr_funOp (C : Context) (S : List CValType) (t : FloatType) (o : FloatUnOp) :
    checkInstr atomC tyOkC C (S ++ [Ty.num (.float t)]) (.floatUnOp t o) =
      some (.normal 1 [] [Ty.num (.float t)]) := by
  have hp : parametricCheck? (@tyOkC C.toTypeCtx) C (S ++ [Ty.num (.float t)])
      (.floatUnOp t o) = none := rfl
  simp only [checkInstr, directStep, atomC, atomicA?, hp, numericCheck?, numericType?,
    Option.bind_some, finishCheck, popOk_fone]
  rfl

theorem node_funop (tys' : List Silmaril.Wasm.SubType) (d : Nat) (t : FloatType) (o : FloatUnOp)
    (a : Wax.Full.Instr Wax.Full.Loc) :
    Convert.node tys' d (.floatUnOp t o) [a] [] = .ok (funopWax o a, []) := by
  cases o <;> rfl

/-- **The hazard, when the operand is foldable**: production hoists the operand as a statement
and applies the operator to a hole. -/
theorem assemble_funop_foldable (tys' : List Silmaril.Wasm.SubType) (d : Nat) (t : FloatType)
    (o : FloatUnOp) (a : Wax.Full.Instr Wax.Full.Loc) (hp : Convert.hasParams a = false)
    (hf : Convert.foldable a = true) :
    Convert.assemble tys' d (.floatUnOp t o) 0 [([], a, [])] [] =
      .ok ([a], funopWax o Convert.hole, []) := by
  simp only [Convert.assemble, Convert.capacity, Convert.needsUnfoldable]
  simp [hp, hf]
  exact node_funop tys' d t o _

/-- **The hazard, when the operand is not foldable**: the operand stays inline. -/
theorem assemble_funop_inline (tys' : List Silmaril.Wasm.SubType) (d : Nat) (t : FloatType)
    (o : FloatUnOp) (a : Wax.Full.Instr Wax.Full.Loc) (hp : Convert.hasParams a = false)
    (hf : Convert.foldable a = false) :
    Convert.assemble tys' d (.floatUnOp t o) 0 [([], a, [])] [] = .ok ([], funopWax o a, []) := by
  simp only [Convert.assemble, Convert.capacity, Convert.needsUnfoldable]
  simp [hp, hf]
  exact node_funop tys' d t o _

theorem reifies_funop {C : Context} {t : FloatType} (o : FloatUnOp) {ca : List Instr}
    {xa : Fold.Term} {wa : Wax.Full.Instr Wax.Full.Loc} (ha : Reifies C ca (.float t) xa wa)
    (hf : Convert.foldable wa = false) :
    Reifies C (ca ++ [.floatUnOp t o]) (.float t)
      (.node (Fold.head (.floatUnOp t o)) 0 [xa] []) (funopWax o wa) where
  check S g rest := by
    rw [List.append_assoc, ha.check]
    simp only [List.singleton_append, checkSeq, padFor, Bool.false_eq_true, ↓reduceIte,
      padStack_zero]
    rw [checkInstr_funOp C S t o]
    simp only [localsOk_nil, resOk_num, Bool.and_self, ↓reduceIte, List.length_append,
      List.length_cons, List.length_nil, Nat.add_sub_cancel, List.take_left']
    rw [show C.initLocals [] = C from rfl, show 1 - (S.length + (0 + 1)) = 0 by omega]
    cases checkSeq atomC tyOkC C (S ++ [Ty.num (.float t)]) false g rest with
    | none => rfl
    | some r => obtain ⟨a, b, c⟩ := r; simp
  fold S stk rest := by
    rw [List.append_assoc, ha.fold]
    have hc := checkInstr_funOp C S t o
    simp only [List.singleton_append, Fold.foldSeq, Stack.oracle, Stack.step, padFor,
      Bool.false_eq_true, ↓reduceIte, padStack_zero, hc, List.length_append, List.length_cons,
      List.length_nil, Nat.add_sub_cancel, List.take_left', show C.initLocals [] = C from rfl]
    rfl
  conv tys' d := by
    simp only [Convert.term, Convert.terms, Convert.forests, ha.conv]
    simp only [bind, Except.bind, pure, Except.pure]
    exact assemble_funop_inline tys' d t o wa ha.noParams hf
  noParams := by cases o <;> rfl

/-- **The full conversion on a foldable operand**: a reified foldable operand under a float
unary operator converts to the statement `wa` followed by the operator on a hole. -/
theorem term_funop_foldable {C : Context} {t : FloatType} (o : FloatUnOp) {ca : List Instr}
    {xa : Fold.Term} {wa : Wax.Full.Instr Wax.Full.Loc} (ha : Reifies C ca (.float t) xa wa)
    (hf : Convert.foldable wa = true) (tys' : List Silmaril.Wasm.SubType) (d : Nat) :
    Convert.term tys' d (.node (Fold.head (.floatUnOp t o)) 0 [xa] []) =
      .ok ([wa], funopWax o Convert.hole, []) := by
  simp only [Convert.term, Convert.terms, Convert.forests, ha.conv]
  simp only [bind, Except.bind, pure, Except.pure]
  exact assemble_funop_foldable tys' d t o wa ha.noParams hf

/-- Validation of a float unary operator on a reified operand, whether or not the operand is
foldable. -/
theorem funop_check {C : Context} {t : FloatType} (o : FloatUnOp) {ca : List Instr}
    {xa : Fold.Term} {wa : Wax.Full.Instr Wax.Full.Loc} (ha : Reifies C ca (.float t) xa wa)
    (S : List CValType) (g : Option (List CValType)) (rest : List Instr) :
    checkSeq atomC tyOkC C S false g ((ca ++ [.floatUnOp t o]) ++ rest) =
      checkSeq atomC tyOkC C (S ++ [Ty.num (.float t)]) false g rest := by
  rw [List.append_assoc, ha.check]
  simp only [List.singleton_append, checkSeq, padFor, Bool.false_eq_true, ↓reduceIte,
    padStack_zero]
  rw [checkInstr_funOp C S t o]
  simp only [localsOk_nil, resOk_num, Bool.and_self, ↓reduceIte, List.length_append,
    List.length_cons, List.length_nil, Nat.add_sub_cancel, List.take_left']
  rw [show C.initLocals [] = C from rfl, show 1 - (S.length + (0 + 1)) = 0 by omega]
  cases checkSeq atomC tyOkC C (S ++ [Ty.num (.float t)]) false g rest with
  | none => rfl
  | some r => obtain ⟨a, b, c⟩ := r; simp

/-- The fold of a float unary operator on a reified operand, whether or not the operand is
foldable. -/
theorem funop_fold {C : Context} {t : FloatType} (o : FloatUnOp) {ca : List Instr}
    {xa : Fold.Term} {wa : Wax.Full.Instr Wax.Full.Loc} (ha : Reifies C ca (.float t) xa wa)
    (S : List CValType) (stk : List Fold.Entry) (rest : List Instr) :
    Fold.foldSeq Stack.oracle ⟨C, S, false⟩ stk ((ca ++ [.floatUnOp t o]) ++ rest) =
      Fold.foldSeq Stack.oracle ⟨C, S ++ [Ty.num (.float t)], false⟩
        ((.node (Fold.head (.floatUnOp t o)) 0 [xa] [], 1) :: stk) rest := by
  rw [List.append_assoc, ha.fold]
  have hc := checkInstr_funOp C S t o
  simp only [List.singleton_append, Fold.foldSeq, Stack.oracle, Stack.step, padFor,
    Bool.false_eq_true, ↓reduceIte, padStack_zero, hc, List.length_append, List.length_cons,
    List.length_nil, Nat.add_sub_cancel, List.take_left', show C.initLocals [] = C from rfl]
  rfl

/-- **The hoisted output as a body**: a float unary operator on a reified foldable operand
converts, as a function body (a forest of one tree), to the two statements `wa` and
`funopWax o _`, with no label uses. -/
theorem forest_funop_foldable {C : Context} {t : FloatType} (o : FloatUnOp) {ca : List Instr}
    {xa : Fold.Term} {wa : Wax.Full.Instr Wax.Full.Loc} (ha : Reifies C ca (.float t) xa wa)
    (hf : Convert.foldable wa = true) (tys' : List Silmaril.Wasm.SubType) (d : Nat) :
    Convert.forest tys' d [.node (Fold.head (.floatUnOp t o)) 0 [xa] []] =
      .ok ([wa, funopWax o Convert.hole], []) := by
  simp only [Convert.forest, Convert.terms, term_funop_foldable o ha hf tys' d]
  rfl

/-! ## Statement prefixes: generic composition -/

/-- The validation equation of a reified code. -/
def CheckEq (C : Context) (code : List Instr) (t : CValType) : Prop :=
  ∀ (S : List CValType) (g : Option (List CValType)) (rest : List Instr),
    checkSeq atomC tyOkC C S false g (code ++ rest) = checkSeq atomC tyOkC C (S ++ [t]) false g rest

/-- The fold equation of a reified code. -/
def FoldEq (C : Context) (code : List Instr) (t : CValType) (x : Fold.Term) : Prop :=
  ∀ (S : List CValType) (stk : List Fold.Entry) (rest : List Instr),
    Fold.foldSeq Stack.oracle ⟨C, S, false⟩ stk (code ++ rest) =
      Fold.foldSeq Stack.oracle ⟨C, S ++ [t], false⟩ ((x, 1) :: stk) rest

theorem check2 {C : Context} {ca cb : List Instr} {ta tb : CValType} {tr : NumType} {h : Instr}
    (hca : CheckEq C ca ta) (hcb : CheckEq C cb tb)
    (hci : ∀ S, checkInstr atomC tyOkC C (S ++ [ta, tb]) h = some (.normal 2 [] [Ty.num tr])) :
    CheckEq C (ca ++ cb ++ [h]) (Ty.num tr) := by
  intro S g rest
  simp only [List.append_assoc]
  rw [hca, hcb]
  simp only [checkSeq, padFor, Bool.false_eq_true, ↓reduceIte,
    padStack_zero, List.append_assoc, List.cons_append, List.nil_append]
  rw [hci S]
  simp only [localsOk_nil, resOk_num, Bool.and_self, ↓reduceIte]
  have hs : List.take ((S ++ [ta, tb]).length - 2) (S ++ [ta, tb]) = S := by simp
  rw [show C.initLocals [] = C from rfl, hs]
  have h2 : 2 - (S ++ [ta, tb]).length = 0 := by simp
  rw [h2]
  cases checkSeq atomC tyOkC C (S ++ [Ty.num tr]) false g rest with
  | none => rfl
  | some r => obtain ⟨a, b, c⟩ := r; simp

theorem fold2 {C : Context} {ca cb : List Instr} {ta tb : CValType} {tr : NumType} {h : Instr}
    {xa xb : Fold.Term} (hca : FoldEq C ca ta xa) (hcb : FoldEq C cb tb xb)
    (hci : ∀ S, checkInstr atomC tyOkC C (S ++ [ta, tb]) h = some (.normal 2 [] [Ty.num tr]))
    (hb : ∀ s, Fold.foldBodies Stack.oracle s h = []) :
    FoldEq C (ca ++ cb ++ [h]) (Ty.num tr) (.node (Fold.head h) 0 [xa, xb] []) := by
  intro S stk rest
  simp only [List.append_assoc]
  rw [hca, hcb]
  have hc := hci S
  simp only [Fold.foldSeq, Stack.oracle, Stack.step, padFor,
    Bool.false_eq_true, ↓reduceIte, padStack_zero, List.append_assoc, List.cons_append,
    List.nil_append, hc]
  have hs : List.take ((S ++ [ta, tb]).length - 2) (S ++ [ta, tb]) = S := by simp
  simp only [List.length_cons, List.length_nil, hs, show C.initLocals [] = C from rfl]
  simp only [Stack.oracle] at hb
  simp only [Fold.push, hb]
  rfl

/-! ## The general last-prefix cut -/

/-- **Production's `Convert.assemble`, in general**: with no hole operands and no bodies, full
capacity, and operands with no block parameters and no label uses, it emits `cutPre` and applies
the node to `cutOps`. -/
theorem assemble_cut (tys' : List Silmaril.Wasm.SubType) (d : Nat) (h : Instr)
    (cs : List Convert.Conv) (hcap : Convert.capacity h cs.length = cs.length)
    (hnp : ∀ c ∈ cs, Convert.hasParams c.2.1 = false) (hlab : ∀ c ∈ cs, c.2.2 = [])
    {e : Wax.Full.Instr Wax.Full.Loc} {u : List Nat}
    (hnode : Convert.node tys' d h (cutOps (Convert.needsUnfoldable h) cs) [] = .ok (e, u)) :
    Convert.assemble tys' d h 0 cs [] = .ok (cutPre (Convert.needsUnfoldable h) cs, e, u) := by
  have hblk : (cs.zipIdx.filter fun ((_, e, _), _) => Convert.hasParams e) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    obtain ⟨c, i⟩ := x
    have := hnp c (List.fst_mem_of_mem_zipIdx hx)
    obtain ⟨p, w, l⟩ := c
    simpa using this
  have hl : cs.flatMap (·.2.2) = [] := by
    rw [List.flatMap_eq_nil_iff]; exact hlab
  simp only [Convert.assemble, Nat.zero_add, hcap, Nat.min_self, Nat.sub_self, hblk,
    List.getLast?_nil, Option.map_none, Option.getD_none, Nat.zero_max, Nat.max_zero,
    List.flatMap_nil, List.append_nil]
  simp only [cutPre, cutOps, cutAt, lastPre] at hnode ⊢
  simp only [bind, Except.bind]
  split
  · rename_i err heq
    have := heq.symm.trans hnode
    cases this
  · rename_i v heq
    have := heq.symm.trans hnode
    cases this
    simp only [hl, List.nil_append]
    rfl

/-- **Zero-prefix compatibility**: when no operand has a prefix and there is no hazard, nothing is
emitted and every expression stays explicit. -/
theorem cut_noPre (cs : List Convert.Conv) (h0 : ∀ c ∈ cs, c.1 = []) :
    cutPre false cs = [] ∧ cutOps false cs = cs.map (·.2.1) := by
  have hz : lastPre cs = 0 := by
    have : (cs.zipIdx.filter fun ((p, _, _), _) => !p.isEmpty) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x hx
      obtain ⟨c, i⟩ := x
      have := h0 c (List.fst_mem_of_mem_zipIdx hx)
      obtain ⟨p, w, l⟩ := c
      simp_all
    simp [lastPre, this]
  have hc : cutAt false cs = 0 := by simp [cutAt, hz]
  refine ⟨?_, ?_⟩
  · simp only [cutPre, hc, List.take_zero, List.flatMap_nil, List.drop_zero, List.nil_append]
    cases cs with
    | nil => rfl
    | cons c cs => simp [h0 c List.mem_cons_self]
  · simp [cutOps, hc]

/-- The two-operand shape is the general cut at two operands without a hazard. -/
theorem cut_two (pa pb : List (Wax.Full.Instr Wax.Full.Loc)) (wa wb : Wax.Full.Instr Wax.Full.Loc) :
    cutPre false [(pa, wa, []), (pb, wb, [])] = binPre pa wa pb ∧
      cutOps false [(pa, wa, []), (pb, wb, [])] = [binArg wa pb, wb] := by
  cases pb with
  | nil => cases pa <;> simp [cutPre, cutOps, cutAt, lastPre, binPre, binArg, List.zipIdx]
  | cons b pb => cases pa <;> simp [cutPre, cutOps, cutAt, lastPre, binPre, binArg, List.zipIdx]

/-- The one-operand hazard shape is the general cut at one operand under a hazard. -/
theorem cut_one_hazard (p : List (Wax.Full.Instr Wax.Full.Loc)) (w : Wax.Full.Instr Wax.Full.Loc) :
    cutPre true [(p, w, [])] = unPre p w ∧ cutOps true [(p, w, [])] = [unArg w] := by
  cases hf : Convert.foldable w <;> cases p <;>
    simp [cutPre, cutOps, cutAt, lastPre, unPre, unArg, hf, List.zipIdx]

/-- **Production's cut for two operands without a folding hazard.** -/
theorem assemble2 (tys' : List Silmaril.Wasm.SubType) (d : Nat) (h : Instr)
    (f : Wax.Full.Instr Wax.Full.Loc → Wax.Full.Instr Wax.Full.Loc → Wax.Full.Instr Wax.Full.Loc)
    (hcap : Convert.capacity h 2 = 2) (hhaz : Convert.needsUnfoldable h = false)
    (hnode : ∀ a b, Convert.node tys' d h [a, b] [] = .ok (f a b, []))
    (pa pb : List (Wax.Full.Instr Wax.Full.Loc)) (wa wb : Wax.Full.Instr Wax.Full.Loc)
    (hpa : Convert.hasParams wa = false) (hpb : Convert.hasParams wb = false) :
    Convert.assemble tys' d h 0 [(pa, wa, []), (pb, wb, [])] [] =
      .ok (binPre pa wa pb, f (binArg wa pb) wb, []) := by
  obtain ⟨hp, ho⟩ := cut_two pa pb wa wb
  have := assemble_cut tys' d h [(pa, wa, []), (pb, wb, [])] hcap
    (by simp [hpa, hpb]) (by simp) (e := f (binArg wa pb) wb) (u := [])
    (by rw [hhaz, ho]; exact hnode _ _)
  rw [hhaz, hp] at this
  exact this

theorem check1 {C : Context} {ca : List Instr} {ta : CValType} {tr : NumType} {h : Instr}
    (hca : CheckEq C ca ta)
    (hci : ∀ S, checkInstr atomC tyOkC C (S ++ [ta]) h = some (.normal 1 [] [Ty.num tr])) :
    CheckEq C (ca ++ [h]) (Ty.num tr) := by
  intro S g rest
  rw [List.append_assoc, hca]
  simp only [List.singleton_append, checkSeq, padFor, Bool.false_eq_true, ↓reduceIte,
    padStack_zero]
  rw [hci S]
  simp only [localsOk_nil, resOk_num, Bool.and_self, ↓reduceIte, List.length_append,
    List.length_cons, List.length_nil, Nat.add_sub_cancel, List.take_left']
  rw [show C.initLocals [] = C from rfl, show 1 - (S.length + (0 + 1)) = 0 by omega]
  cases checkSeq atomC tyOkC C (S ++ [Ty.num tr]) false g rest with
  | none => rfl
  | some r => obtain ⟨a, b, c⟩ := r; simp

theorem fold1 {C : Context} {ca : List Instr} {ta : CValType} {tr : NumType} {h : Instr}
    {xa : Fold.Term} (hca : FoldEq C ca ta xa)
    (hci : ∀ S, checkInstr atomC tyOkC C (S ++ [ta]) h = some (.normal 1 [] [Ty.num tr]))
    (hb : ∀ s, Fold.foldBodies Stack.oracle s h = []) :
    FoldEq C (ca ++ [h]) (Ty.num tr) (.node (Fold.head h) 0 [xa] []) := by
  intro S stk rest
  rw [List.append_assoc, hca]
  have hc := hci S
  simp only [List.singleton_append, Fold.foldSeq, Stack.oracle, Stack.step, padFor,
    Bool.false_eq_true, ↓reduceIte, padStack_zero, hc, List.length_append, List.length_cons,
    List.length_nil, Nat.add_sub_cancel, List.take_left', show C.initLocals [] = C from rfl]
  simp only [Stack.oracle] at hb
  simp only [Fold.push, hb]
  rfl

/-- **Production's cut for one operand under a folding hazard.** -/
theorem assemble1_hazard (tys' : List Silmaril.Wasm.SubType) (d : Nat) (h : Instr)
    (f : Wax.Full.Instr Wax.Full.Loc → Wax.Full.Instr Wax.Full.Loc)
    (hcap : Convert.capacity h 1 = 1) (hhaz : Convert.needsUnfoldable h = true)
    (hnode : ∀ a, Convert.node tys' d h [a] [] = .ok (f a, []))
    (p : List (Wax.Full.Instr Wax.Full.Loc)) (w : Wax.Full.Instr Wax.Full.Loc)
    (hp : Convert.hasParams w = false) :
    Convert.assemble tys' d h 0 [(p, w, [])] [] = .ok (unPre p w, f (unArg w), []) := by
  obtain ⟨hpre, ho⟩ := cut_one_hazard p w
  have := assemble_cut tys' d h [(p, w, [])] hcap (by simp [hp]) (by simp)
    (e := f (unArg w)) (u := []) (by rw [hhaz, ho]; exact hnode _)
  rw [hhaz, hpre] at this
  exact this

theorem reifiesP_of_reifies {C : Context} {code : List Instr} {nt : NumType} {x : Fold.Term}
    {w : Wax.Full.Instr Wax.Full.Loc} (h : Reifies C code nt x w) : ReifiesP C code nt x [] w :=
  ⟨h.check, h.fold, h.conv, h.noParams⟩

theorem reifies_of_reifiesP {C : Context} {code : List Instr} {nt : NumType} {x : Fold.Term}
    {w : Wax.Full.Instr Wax.Full.Loc} (h : ReifiesP C code nt x [] w) : Reifies C code nt x w :=
  ⟨h.check, h.fold, h.conv, h.noParams⟩

/-- **Two operands without a folding hazard, with prefixes.** -/
theorem reifiesP_two {C : Context} {ca cb : List Instr} {na nb tr : NumType} {h : Instr}
    {xa xb : Fold.Term} {pa pb : List (Wax.Full.Instr Wax.Full.Loc)}
    {wa wb : Wax.Full.Instr Wax.Full.Loc}
    {f : Wax.Full.Instr Wax.Full.Loc → Wax.Full.Instr Wax.Full.Loc → Wax.Full.Instr Wax.Full.Loc}
    (ha : ReifiesP C ca na xa pa wa) (hb : ReifiesP C cb nb xb pb wb)
    (hci : ∀ S, checkInstr atomC tyOkC C (S ++ [Ty.num na, Ty.num nb]) h =
      some (.normal 2 [] [Ty.num tr]))
    (hbod : ∀ s, Fold.foldBodies Stack.oracle s h = [])
    (hcap : Convert.capacity (Fold.head h) 2 = 2)
    (hhaz : Convert.needsUnfoldable (Fold.head h) = false)
    (hnode : ∀ tys' d a b, Convert.node tys' d (Fold.head h) [a, b] [] = .ok (f a b, []))
    (hnp : ∀ a b, Convert.hasParams (f a b) = false) :
    ReifiesP C (ca ++ cb ++ [h]) tr (.node (Fold.head h) 0 [xa, xb] [])
      (binPre pa wa pb) (f (binArg wa pb) wb) where
  check := check2 ha.check hb.check hci
  fold := fold2 ha.fold hb.fold hci hbod
  conv tys' d := by
    simp only [Convert.term, Convert.terms, Convert.forests, ha.conv, hb.conv]
    simp only [bind, Except.bind, pure, Except.pure]
    exact assemble2 tys' d (Fold.head h) f hcap hhaz (hnode tys' d) pa pb wa wb ha.noParams
      hb.noParams
  noParams := hnp _ _

/-- **One operand under a folding hazard, with a prefix.** -/
theorem reifiesP_hazard {C : Context} {ca : List Instr} {na tr : NumType} {h : Instr}
    {xa : Fold.Term} {pa : List (Wax.Full.Instr Wax.Full.Loc)} {wa : Wax.Full.Instr Wax.Full.Loc}
    {f : Wax.Full.Instr Wax.Full.Loc → Wax.Full.Instr Wax.Full.Loc}
    (ha : ReifiesP C ca na xa pa wa)
    (hci : ∀ S, checkInstr atomC tyOkC C (S ++ [Ty.num na]) h = some (.normal 1 [] [Ty.num tr]))
    (hbod : ∀ s, Fold.foldBodies Stack.oracle s h = [])
    (hcap : Convert.capacity (Fold.head h) 1 = 1)
    (hhaz : Convert.needsUnfoldable (Fold.head h) = true)
    (hnode : ∀ tys' d a, Convert.node tys' d (Fold.head h) [a] [] = .ok (f a, []))
    (hnp : ∀ a, Convert.hasParams (f a) = false) :
    ReifiesP C (ca ++ [h]) tr (.node (Fold.head h) 0 [xa] []) (unPre pa wa) (f (unArg wa)) where
  check := check1 ha.check hci
  fold := fold1 ha.fold hci hbod
  conv tys' d := by
    simp only [Convert.term, Convert.terms, Convert.forests, ha.conv]
    simp only [bind, Except.bind, pure, Except.pure]
    exact assemble1_hazard tys' d (Fold.head h) f hcap hhaz (hnode tys' d) pa wa ha.noParams
  noParams := hnp _

/-! ## Statement prefixes: operator instances -/

theorem reifiesP_bin {C : Context} {t : IntType} (o : IntBinOp) {ca cb : List Instr}
    {xa xb : Fold.Term} {pa pb : List (Wax.Full.Instr Wax.Full.Loc)}
    {wa wb : Wax.Full.Instr Wax.Full.Loc}
    (ha : ReifiesP C ca (.int t) xa pa wa) (hb : ReifiesP C cb (.int t) xb pb wb) :
    ReifiesP C (ca ++ cb ++ [.intBinOp t o]) (.int t)
      (.node (Fold.head (.intBinOp t o)) 0 [xa, xb] []) (binPre pa wa pb)
      (binBody o (binArg wa pb) wb) :=
  reifiesP_two ha hb (checkInstr_binOp C · t o) (fun _ => rfl) rfl rfl
    (fun _ _ a b => by cases o <;> rfl) (fun _ _ => by cases o <;> rfl)

theorem reifiesP_fbin {C : Context} {t : FloatType} (o : FloatBinOp) {ca cb : List Instr}
    {xa xb : Fold.Term} {pa pb : List (Wax.Full.Instr Wax.Full.Loc)}
    {wa wb : Wax.Full.Instr Wax.Full.Loc}
    (ha : ReifiesP C ca (.float t) xa pa wa) (hb : ReifiesP C cb (.float t) xb pb wb) :
    ReifiesP C (ca ++ cb ++ [.floatBinOp t o]) (.float t)
      (.node (Fold.head (.floatBinOp t o)) 0 [xa, xb] []) (binPre pa wa pb)
      (fbinWax o (binArg wa pb) wb) :=
  reifiesP_two ha hb (checkInstr_fbinOp C · t o) (fun _ => rfl) rfl rfl
    (fun _ _ a b => by cases o <;> rfl) (fun _ _ => by cases o <;> rfl)

theorem reifiesP_fcmp {C : Context} {t : FloatType} (o : FloatRelOp) {ca cb : List Instr}
    {xa xb : Fold.Term} {pa pb : List (Wax.Full.Instr Wax.Full.Loc)}
    {wa wb : Wax.Full.Instr Wax.Full.Loc}
    (ha : ReifiesP C ca (.float t) xa pa wa) (hb : ReifiesP C cb (.float t) xb pb wb) :
    ReifiesP C (ca ++ cb ++ [.floatRelOp t o]) (.int .i32)
      (.node (Fold.head (.floatRelOp t o)) 0 [xa, xb] []) (binPre pa wa pb)
      (fcmpWax o (binArg wa pb) wb) :=
  reifiesP_two ha hb (checkInstr_frelOp C · t o) (fun _ => rfl) rfl rfl
    (fun _ _ a b => by simp only [Convert.node, fcmpWax, fcmpOp_eq]; rfl) (fun _ _ => rfl)

theorem reifiesP_icmp {C : Context} {t : IntType} (o : IntRelOp) {ca cb : List Instr}
    {xa xb : Fold.Term} {pa pb : List (Wax.Full.Instr Wax.Full.Loc)}
    {wa wb : Wax.Full.Instr Wax.Full.Loc}
    (ha : ReifiesP C ca (.int t) xa pa wa) (hb : ReifiesP C cb (.int t) xb pb wb) :
    ReifiesP C (ca ++ cb ++ [.intRelOp t o]) (.int .i32)
      (.node (Fold.head (.intRelOp t o)) 0 [xa, xb] []) (binPre pa wa pb)
      (icmpWax o (binArg wa pb) wb) :=
  reifiesP_two ha hb (checkInstr_irelOp C · t o) (fun _ => rfl) rfl rfl
    (fun _ _ a b => by simp only [Convert.node, icmpWax, icmpOp_eq]; rfl) (fun _ _ => rfl)

theorem reifiesP_funop {C : Context} {t : FloatType} (o : FloatUnOp) {ca : List Instr}
    {xa : Fold.Term} {pa : List (Wax.Full.Instr Wax.Full.Loc)} {wa : Wax.Full.Instr Wax.Full.Loc}
    (ha : ReifiesP C ca (.float t) xa pa wa) :
    ReifiesP C (ca ++ [.floatUnOp t o]) (.float t) (.node (Fold.head (.floatUnOp t o)) 0 [xa] [])
      (unPre pa wa) (funopWax o (unArg wa)) :=
  reifiesP_hazard ha (checkInstr_funOp C · t o) (fun _ => rfl) rfl rfl
    (fun tys' d a => node_funop tys' d t o a) (fun _ => by cases o <;> rfl)

/-- A prefix-reified body converts, as a function body, to its prefix and then its expression. -/
theorem forest_reifiedP {C : Context} {code : List Instr} {nt : NumType} {x : Fold.Term}
    {pre : List (Wax.Full.Instr Wax.Full.Loc)} {w : Wax.Full.Instr Wax.Full.Loc}
    (h : ReifiesP C code nt x pre w) (tys' : List Silmaril.Wasm.SubType) (d : Nat) :
    Convert.forest tys' d [x] = .ok (pre ++ [w], []) := by
  simp only [Convert.forest, Convert.terms, h.conv]
  simp [bind, Except.bind, pure, Except.pure]


/-! ## One operand without a folding hazard -/

/-- The one-operand shape without a hazard: the operand's prefix passes through unchanged. -/
theorem cut_one (p : List (Wax.Full.Instr Wax.Full.Loc)) (w : Wax.Full.Instr Wax.Full.Loc) :
    cutPre false [(p, w, [])] = p ∧ cutOps false [(p, w, [])] = [w] := by
  cases p <;> simp [cutPre, cutOps, cutAt, lastPre, List.zipIdx]

/-- **Production's cut for one operand without a folding hazard**, from the general cut. -/
theorem assemble1 (tys' : List Silmaril.Wasm.SubType) (d : Nat) (h : Instr)
    (f : Wax.Full.Instr Wax.Full.Loc → Wax.Full.Instr Wax.Full.Loc)
    (hcap : Convert.capacity h 1 = 1) (hhaz : Convert.needsUnfoldable h = false)
    (hnode : ∀ a, Convert.node tys' d h [a] [] = .ok (f a, []))
    (p : List (Wax.Full.Instr Wax.Full.Loc)) (w : Wax.Full.Instr Wax.Full.Loc)
    (hp : Convert.hasParams w = false) :
    Convert.assemble tys' d h 0 [(p, w, [])] [] = .ok (p, f w, []) := by
  obtain ⟨hpre, ho⟩ := cut_one p w
  have := assemble_cut tys' d h [(p, w, [])] hcap (by simp [hp]) (by simp)
    (e := f w) (u := []) (by rw [hhaz, ho]; exact hnode _)
  rw [hhaz, hpre] at this
  exact this

/-- **One operand without a folding hazard, with a prefix**: the prefix passes through. -/
theorem reifiesP_one {C : Context} {ca : List Instr} {na tr : NumType} {h : Instr}
    {xa : Fold.Term} {pa : List (Wax.Full.Instr Wax.Full.Loc)} {wa : Wax.Full.Instr Wax.Full.Loc}
    {f : Wax.Full.Instr Wax.Full.Loc → Wax.Full.Instr Wax.Full.Loc}
    (ha : ReifiesP C ca na xa pa wa)
    (hci : ∀ S, checkInstr atomC tyOkC C (S ++ [Ty.num na]) h = some (.normal 1 [] [Ty.num tr]))
    (hbod : ∀ s, Fold.foldBodies Stack.oracle s h = [])
    (hcap : Convert.capacity (Fold.head h) 1 = 1)
    (hhaz : Convert.needsUnfoldable (Fold.head h) = false)
    (hnode : ∀ tys' d a, Convert.node tys' d (Fold.head h) [a] [] = .ok (f a, []))
    (hnp : ∀ a, Convert.hasParams (f a) = false) :
    ReifiesP C (ca ++ [h]) tr (.node (Fold.head h) 0 [xa] []) pa (f wa) where
  check := check1 ha.check hci
  fold := fold1 ha.fold hci hbod
  conv tys' d := by
    simp only [Convert.term, Convert.terms, Convert.forests, ha.conv]
    simp only [bind, Except.bind, pure, Except.pure]
    exact assemble1 tys' d (Fold.head h) f hcap hhaz (hnode tys' d) pa wa ha.noParams
  noParams := hnp _

theorem reifiesP_eqz {C : Context} {t : IntType} {ca : List Instr} {xa : Fold.Term}
    {pa : List (Wax.Full.Instr Wax.Full.Loc)} {wa : Wax.Full.Instr Wax.Full.Loc}
    (ha : ReifiesP C ca (.int t) xa pa wa) :
    ReifiesP C (ca ++ [.intTestOp t .eqz]) (.int .i32)
      (.node (Fold.head (.intTestOp t .eqz)) 0 [xa] []) pa (eqzWax wa) :=
  reifiesP_one ha (checkInstr_eqz C · t) (fun _ => rfl) rfl rfl (fun _ _ _ => rfl) (fun _ => rfl)

/-! ## Statement prefixes through calls, `select`, blocks and `if` -/

/-- The validation equation of a body checked against its own result type, for a prefixed body. -/
theorem body_checkP {C : Context} {code : List Instr} {t : NumType} {x : Fold.Term}
    {pre : List (Wax.Full.Instr Wax.Full.Loc)} {w : Wax.Full.Instr Wax.Full.Loc}
    (h : ReifiesP C code t x pre w) :
    checkSeq atomC tyOkC C [] false (some [Ty.num t]) code = some ([Ty.num t], [], 0) := by
  have hc := h.check [] (some [Ty.num t]) []
  rw [List.append_nil] at hc
  rw [hc]
  simp only [List.nil_append, checkSeq, endPad, Bool.false_eq_true, ↓reduceIte,
    List.replicate_zero, resOk_num, Bool.and_true]
  have hs : resSub C.toTypeCtx [Ty.num t] [Ty.num t] = true := resSub_num _ [t]
  simp [hs]

theorem check_argsP (C : Context) : ∀ (as : List (ReifiedP C)) (S : List CValType)
    (g : Option (List CValType)) (rest : List Instr),
    checkSeq atomC tyOkC C S false g (as.flatMap (·.code) ++ rest) =
      checkSeq atomC tyOkC C (S ++ as.map (fun a => Ty.num a.nt)) false g rest
  | [], S, g, rest => by simp
  | a :: as, S, g, rest => by
    rw [List.flatMap_cons, List.append_assoc, a.ok.check, check_argsP C as]
    simp

theorem fold_argsP (C : Context) : ∀ (as : List (ReifiedP C)) (S : List CValType)
    (stk : List Fold.Entry) (rest : List Instr),
    Fold.foldSeq Stack.oracle ⟨C, S, false⟩ stk (as.flatMap (·.code) ++ rest) =
      Fold.foldSeq Stack.oracle ⟨C, S ++ as.map (fun a => Ty.num a.nt), false⟩
        ((as.map (·.term)).reverse.map (·, 1) ++ stk) rest
  | [], S, stk, rest => by simp
  | a :: as, S, stk, rest => by
    rw [List.flatMap_cons, List.append_assoc, a.ok.fold, fold_argsP C as]
    simp

theorem terms_argsP {C : Context} (tys' : List Silmaril.Wasm.SubType) (d : Nat) :
    ∀ as : List (ReifiedP C),
      Convert.terms tys' d (as.map (·.term)) = .ok (ReifiedP.convs as)
  | [] => rfl
  | a :: as => by
    simp only [List.map_cons, Convert.terms, a.ok.conv, terms_argsP tys' d as]
    rfl

/-- **A direct call on prefixed operands**: production's general cut over the operands. -/
theorem reifiesP_call (C : Context) (f : FuncIdx) (d : DefType) (ps rs : Ty (.list .val))
    (rt : NumType) (hf : C.funcs[f.toNat]? = some d) (hd : funcOfDef? d = some (ps, rs))
    (as : List (ReifiedP C)) (hps : ps.toList = as.map fun a => Ty.num a.nt)
    (hrs : rs.toList = [Ty.num rt]) :
    ReifiesP C (as.flatMap (·.code) ++ [.call f]) rt
      (.node (Fold.head (.call f)) 0 (as.map (·.term)) [])
      (cutPre false (ReifiedP.convs as))
      (Convert.mk (.call (Convert.mk (.get (Convert.ident (Convert.funcName f.toNat))))
        (cutOps false (ReifiedP.convs as)))) where
  check S g rest := by
    have hps' : ps.toList = (as.map (·.nt)).map (Ty.num ·) := by rw [hps, List.map_map]; rfl
    have htys : as.map (fun a => Ty.num a.nt) = (as.map (·.nt)).map (Ty.num ·) := by
      simp [List.map_map]
    rw [List.append_assoc, check_argsP, htys, List.singleton_append,
      check_call C S f d ps rs _ rt hf hd hps' hrs]
  fold S stk rest := by
    have hps' : ps.toList = (as.map (·.nt)).map (Ty.num ·) := by rw [hps, List.map_map]; rfl
    have htys : as.map (fun a => Ty.num a.nt) = (as.map (·.nt)).map (Ty.num ·) := by
      simp [List.map_map]
    rw [List.append_assoc, fold_argsP, htys, List.singleton_append,
      fold_call C S f d ps rs _ rt hf hd hps' hrs (as.map (·.term)) (by simp) stk rest]
  conv tys' d' := by
    simp only [Convert.term, terms_argsP, Convert.forests, bind, Except.bind, pure, Except.pure]
    exact assemble_cut tys' d' (Fold.head (.call f)) (ReifiedP.convs as)
      (by simp [ReifiedP.convs]; rfl) (by simp [ReifiedP.convs]; exact fun a _ => a.ok.noParams)
      (by simp [ReifiedP.convs]) rfl
  noParams := rfl

/-- **`select` on prefixed operands**: the general cut over its three operands, with the condition
tag first as production writes it. -/
theorem reifiesP_select {C : Context} {nt : NumType} {ca cb cc : List Instr}
    {xa xb xc : Fold.Term} {pa pb pc : List (Wax.Full.Instr Wax.Full.Loc)}
    {wa wb wc : Wax.Full.Instr Wax.Full.Loc}
    (ha : ReifiesP C ca nt xa pa wa) (hb : ReifiesP C cb nt xb pb wb)
    (hc : ReifiesP C cc (.int .i32) xc pc wc) :
    ReifiesP C (ca ++ cb ++ cc ++ [.select none]) nt
      (.node (Fold.head (.select none)) 0 [xa, xb, xc] [])
      (cutPre false [(pa, wa, []), (pb, wb, []), (pc, wc, [])])
      (selectWax ((cutOps false [(pa, wa, []), (pb, wb, []), (pc, wc, [])]).getD 2 Convert.hole)
        ((cutOps false [(pa, wa, []), (pb, wb, []), (pc, wc, [])]).getD 0 Convert.hole)
        ((cutOps false [(pa, wa, []), (pb, wb, []), (pc, wc, [])]).getD 1 Convert.hole)) where
  check S g rest := by
    simp only [List.append_assoc]
    rw [ha.check, hb.check, hc.check]
    simp only [checkSeq, padFor, Bool.false_eq_true, ↓reduceIte,
      padStack_zero, List.append_assoc, List.cons_append, List.nil_append]
    rw [checkInstr_select C S nt]
    simp only [localsOk_nil, resOk_num, Bool.and_self, ↓reduceIte]
    have hs : List.take ((S ++ [Ty.num nt, Ty.num nt, Ty.num (.int .i32)]).length - 3)
        (S ++ [Ty.num nt, Ty.num nt, Ty.num (.int .i32)]) = S := by simp
    rw [show C.initLocals [] = C from rfl, hs]
    have h3 : 3 - (S ++ [Ty.num nt, Ty.num nt, Ty.num (.int .i32)]).length = 0 := by simp
    rw [h3]
    cases checkSeq atomC tyOkC C (S ++ [Ty.num nt]) false g rest with
    | none => rfl
    | some r => obtain ⟨a, b, c⟩ := r; simp
  fold S stk rest := by
    simp only [List.append_assoc]
    rw [ha.fold, hb.fold, hc.fold]
    have hi := checkInstr_select C S nt
    simp only [Fold.foldSeq, Stack.oracle, Stack.step, padFor,
      Bool.false_eq_true, ↓reduceIte, padStack_zero, List.append_assoc, List.cons_append,
      List.nil_append, hi]
    have hs : List.take ((S ++ [Ty.num nt, Ty.num nt, Ty.num (.int .i32)]).length - 3)
        (S ++ [Ty.num nt, Ty.num nt, Ty.num (.int .i32)]) = S := by simp
    simp only [List.length_cons, List.length_nil, hs, show C.initLocals [] = C from rfl]
    rfl
  conv tys' d := by
    simp only [Convert.term, Convert.terms, Convert.forests, ha.conv, hb.conv, hc.conv]
    simp only [bind, Except.bind, pure, Except.pure]
    exact assemble_cut tys' d (Fold.head (.select none)) [(pa, wa, []), (pb, wb, []), (pc, wc, [])]
      rfl (by simp [ha.noParams, hb.noParams, hc.noParams]) (by simp) rfl
  noParams := rfl

theorem checkInstr_blockP (C : Context) (S : List CValType) {code : List Instr} {t : NumType}
    {x : Fold.Term} {pre : List (Wax.Full.Instr Wax.Full.Loc)} {w : Wax.Full.Instr Wax.Full.Loc}
    (h : ReifiesP (C.withLabel [Ty.num t]) code t x pre w) :
    checkInstr atomC tyOkC C S (.block (.value (.num t)) code) = some (.normal 0 [] [Ty.num t]) := by
  have hr : resOk tyOkC C.toTypeCtx [] = true := rfl
  simp only [checkInstr, blockType_num, hr, resOk_num, Bool.and_self, ↓reduceIte, body_checkP h,
    localsOk_nil, stepA]
  have : topSub C.toTypeCtx S [] = true := by
    simp [topSub, resSub]; with_unfolding_all rfl
  simp [this]

/-- **A value-typed block with a prefixed body**: the body's prefix stays inside the block, whose
own prefix is empty. -/
theorem reifiesP_block {C : Context} {code : List Instr} {t : NumType} {x : Fold.Term}
    {pre : List (Wax.Full.Instr Wax.Full.Loc)} {w : Wax.Full.Instr Wax.Full.Loc}
    (h : ReifiesP (C.withLabel [Ty.num t]) code t x pre w) :
    ReifiesP C [.block (.value (.num t)) code] t
      (.node (Fold.head (.block (.value (.num t)) code)) 0 [] [[x]]) []
      (Convert.mk (.block none ⟨[], [Convert.numType t]⟩ (Convert.L (pre ++ [w])))) where
  check S g rest := by
    simp only [List.singleton_append, checkSeq, padFor, Bool.false_eq_true, ↓reduceIte,
      padStack_zero]
    rw [checkInstr_blockP C S h]
    simp only [localsOk_nil, resOk_num, Bool.and_self, ↓reduceIte, Nat.sub_zero, List.take_length]
    rw [show C.initLocals [] = C from rfl]
    cases checkSeq atomC tyOkC C (S ++ [Ty.num t]) false g rest with
    | none => rfl
    | some r => obtain ⟨a, b, c⟩ := r; simp
  fold S stk rest := by
    have hc := checkInstr_blockP C S h
    have hb : Fold.foldSeq Stack.oracle ⟨C.withLabel [Ty.num t], [], false⟩ [] code = [(x, 1)] := by
      have := h.fold [] [] []
      rw [List.append_nil] at this
      rw [this]; rfl
    simp only [Stack.oracle] at hb
    simp only [List.singleton_append, Fold.foldSeq, Stack.oracle, Stack.step, padFor,
      Bool.false_eq_true, ↓reduceIte, padStack_zero, hc, Nat.sub_zero, List.take_length,
      show C.initLocals [] = C from rfl, Fold.foldBodies, Stack.body, blockType_num, hb]
    rfl
  conv tys' d := by
    have hh : Fold.head (.block (.value (.num t)) code) = .block (.value (.num t)) [] := rfl
    simp only [Convert.term, Convert.terms, Convert.forests, h.conv, hh]
    simp [bind, Except.bind, pure, Except.pure, Convert.assemble, Convert.capacity,
      Convert.needsUnfoldable, Convert.node, Convert.blockType, Convert.valType, Convert.labelIf]
  noParams := rfl

theorem checkInstr_ifP (C : Context) (S : List CValType) {ct ce : List Instr} {t : NumType}
    {xt xe : Fold.Term} {pt pe : List (Wax.Full.Instr Wax.Full.Loc)}
    {wt we : Wax.Full.Instr Wax.Full.Loc}
    (ht : ReifiesP (C.withLabel [Ty.num t]) ct t xt pt wt)
    (he : ReifiesP (C.withLabel [Ty.num t]) ce t xe pe we) :
    checkInstr atomC tyOkC C (S ++ [Ty.num (.int .i32)]) (.if_ (.value (.num t)) ct ce) =
      some (.normal 1 [] [Ty.num t]) := by
  have hr : resOk tyOkC C.toTypeCtx [] = true := rfl
  simp only [checkInstr, blockType_num, hr, resOk_num, Bool.and_self, ↓reduceIte, body_checkP ht,
    body_checkP he, localsOk_nil, stepA, List.nil_append]
  have h' : topSub C.toTypeCtx (S ++ [Ty.num (.int .i32)]) [Ty.i32] = true :=
    topSub_num C.toTypeCtx S [.int .i32]
  simp [h']

/-- **A value-typed `if` with prefixes**: the condition's prefix becomes the `if`'s prefix
(production's capacity-1 cut), and each branch's prefix stays inside its branch. -/
theorem reifiesP_if {C : Context} {cc ct ce : List Instr} {t : NumType} {xc xt xe : Fold.Term}
    {pc pt pe : List (Wax.Full.Instr Wax.Full.Loc)} {wc wt we : Wax.Full.Instr Wax.Full.Loc}
    (hc : ReifiesP C cc (.int .i32) xc pc wc)
    (ht : ReifiesP (C.withLabel [Ty.num t]) ct t xt pt wt)
    (he : ReifiesP (C.withLabel [Ty.num t]) ce t xe pe we) :
    ReifiesP C (cc ++ [.if_ (.value (.num t)) ct ce]) t
      (.node (Fold.head (.if_ (.value (.num t)) ct ce)) 0 [xc] [[xt], [xe]]) pc
      (Convert.mk (.if_ none ⟨[], [Convert.numType t]⟩ wc (Convert.L (pt ++ [wt]))
        (some (Convert.L (pe ++ [we]))))) where
  check S g rest := by
    rw [List.append_assoc, hc.check]
    simp only [List.singleton_append, checkSeq, padFor, Bool.false_eq_true, ↓reduceIte,
      padStack_zero]
    rw [checkInstr_ifP C S ht he]
    simp only [localsOk_nil, resOk_num, Bool.and_self, ↓reduceIte, List.length_append,
      List.length_cons, List.length_nil, Nat.add_sub_cancel, List.take_left']
    rw [show C.initLocals [] = C from rfl, show 1 - (S.length + (0 + 1)) = 0 by omega]
    cases checkSeq atomC tyOkC C (S ++ [Ty.num t]) false g rest with
    | none => rfl
    | some r => obtain ⟨a, b, c⟩ := r; simp
  fold S stk rest := by
    rw [List.append_assoc, hc.fold]
    have hi := checkInstr_ifP C S ht he
    have hbt : Fold.foldSeq Stack.oracle ⟨C.withLabel [Ty.num t], [], false⟩ [] ct = [(xt, 1)] := by
      have := ht.fold [] [] []
      rw [List.append_nil] at this
      rw [this]; rfl
    have hbe : Fold.foldSeq Stack.oracle ⟨C.withLabel [Ty.num t], [], false⟩ [] ce = [(xe, 1)] := by
      have := he.fold [] [] []
      rw [List.append_nil] at this
      rw [this]; rfl
    simp only [Stack.oracle] at hbt hbe
    simp only [List.singleton_append, Fold.foldSeq, Stack.oracle, Stack.step, padFor,
      Bool.false_eq_true, ↓reduceIte, padStack_zero, hi, List.length_append, List.length_cons,
      List.length_nil, Nat.add_sub_cancel, List.take_left', show C.initLocals [] = C from rfl,
      Fold.foldBodies, Stack.body, blockType_num, hbt, hbe]
    rfl
  conv tys' d := by
    have hh : Fold.head (.if_ (.value (.num t)) ct ce) = .if_ (.value (.num t)) [] [] := rfl
    simp only [Convert.term, Convert.terms, Convert.forests, hc.conv, ht.conv, he.conv, hh]
    cases pc <;> simp [bind, Except.bind, pure, Except.pure, Convert.assemble, Convert.capacity,
      Convert.needsUnfoldable, hc.noParams, List.zipIdx, Convert.node, Convert.blockType,
      Convert.valType, Convert.labelIf]
  noParams := rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ReifyP
