module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LCallAst.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Writes.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Input.Thms
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamLCallDecompileKit

@[expose] public section

/-! # Proofs: production decompile of every `LCall` module

The module-level structure is that of the fixed two-type section (`types2`, `dts2`, `dOf`), as
for `ktreesMod`. Function `i` additionally declares `nl` locals of its width and its body
writes locals before its value:

* **The body context** `bodyOf fs f`: the module context `ctxOf fs`, the two parameters, then
  the `nl` declared locals, all of the function's width and all `set` (`bodyOf_loc`). Function
  `j` has the defined type `dOf w` of its width (`bodyOf_func`), whose signature is
  `(w, w) → w` (`funcOfDef_dOf`).
* **Trees** (`reifies_tree`): by induction, with `reifies_local`, `reifies_int`, `reifies_bin`
  and `reifies_call` (`Reify.Thms`). A call's target lookup uses `LCTree.callsOk`, and the
  function count bound makes the call index exact.
* **Writes** (`reifies_set`, `reifies_sets`): `reifiesS_set` (`Writes.Thms`) on each reified
  write value. The value has no prefix, so the statement is `x_k = a`.
* **Bodies** (`body_lc`): `forest_seq` composes the writes and the value: production validation
  succeeds, the fold gives one tree per write then the value's tree (`lcTerms`), and the forest
  converts to `lcStmts`.
* **Module**: validation, fold and fields follow; the declarations of the declared locals are
  `DStmt.decl` (`decls_eq`), and exports use the kit's `expOf` facts.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.LCallDecompileP

open Silmaril.Wasm Silmaril.Wasm.Validation Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param

/-! ## Fold trees and statements -/

/-- The fold tree of a tree. -/
def treeTerm {t : IntType} {n : Nat} : LCTree t n → Fold.Term
  | .local k => .node (Fold.head (.localGet ⟨Convert.idx k.val⟩)) 0 [] []
  | .lit b => .node (Fold.head (.intConst t b)) 0 [] []
  | .bin o a b => .node (Fold.head (.intBinOp t o)) 0 [treeTerm a, treeTerm b] []
  | .call j a b => .node (Fold.head (.call ⟨Convert.idx j⟩)) 0 [treeTerm a, treeTerm b] []

/-- The fold tree of a write `x_k := a`. -/
def setTerm {t : IntType} {n : Nat} (w : Fin n × LCTree t n) : Fold.Term :=
  .node (Fold.head (.localSet ⟨Convert.idx w.1.val⟩)) 0 [treeTerm w.2] []

/-- The fold trees of a body: one per write, then the value's. -/
def lcTerms (f : LCFn) : List Fold.Term := f.ws.map setTerm ++ [treeTerm f.e]

/-- The statements of a body: one per write, then the value. -/
def lcStmts (f : LCFn) : List (Wax.Full.Instr Wax.Full.Loc) :=
  f.ws.map (fun w => setWax w.1.val w.2.wax) ++ [f.e.wax]

/-! ## The module context -/

/-- The Wasm function of an `LCFn`. -/
def lcFunc (f : LCFn) : Func :=
  Func.mk (tyIdx f.t) (List.replicate f.nl (.num (.int f.t))) (lcCode f)

theorem funcs_lcMod (fs : List (String × LCFn)) : (lcMod fs).funcs = fs.map fun p => lcFunc p.2 :=
  rfl

/-- The defined types of the functions, in order. -/
def fdts (fs : List (String × LCFn)) : List DefType := fs.map fun p => dOf p.2.t

theorem type_tyIdx (t : IntType) :
    ({ types := dts2 } : Context).type? (tyIdx t) = some (dOf t) := by
  cases t <;> with_unfolding_all rfl

theorem fdts_eq (fs : List (String × LCFn)) :
    (lcMod fs).funcs.mapM (fun f => ({ types := dts2 } : Context).type? f.type) =
      some (fdts fs) := by
  rw [funcs_lcMod, List.mapM_map]
  exact optMapM fun p _ => type_tyIdx p.2.t

def ctxOf (fs : List (String × LCFn)) : Context :=
  moduleCtx (lcMod fs) (moduleCtx' (lcMod fs) dts2 [] (fdts fs)) [] [] [] [] []

/-- The body context of `f` in the containing module: two parameters and `nl` declared locals,
all of `f`'s width. -/
def bodyOf (fs : List (String × LCFn)) (f : LCFn) : Context :=
  (ctxOf fs).funcBody [Ty.num (.int f.t), Ty.num (.int f.t)] [Ty.num (.int f.t)]
    (List.replicate f.nl ⟨.set, Ty.num (.int f.t)⟩)

theorem type_ctx (fs : List (String × LCFn)) (t : IntType) :
    (ctxOf fs).type? (tyIdx t) = some (dOf t) := by
  cases t <;> with_unfolding_all rfl

theorem bodyOf_loc (fs : List (String × LCFn)) (f : LCFn) (k : Nat) (hk : k < 2 + f.nl) :
    (bodyOf fs f).locals[k]? = some ⟨.set, Ty.num (.int f.t)⟩ := by
  simp only [bodyOf, Context.funcBody, List.map_cons, List.map_nil]
  match k, hk with
  | 0, _ => rfl
  | 1, _ => rfl
  | k + 2, hk =>
    simp only [List.cons_append, List.nil_append, List.getElem?_cons_succ,
      List.getElem?_replicate]
    split
    · rfl
    · omega

theorem bodyOf_funcs (fs : List (String × LCFn)) (f : LCFn) : (bodyOf fs f).funcs = fdts fs := by
  simp [bodyOf, ctxOf, moduleCtx, moduleCtx', Context.funcBody, CExternType.funcs]

/-- **The actual function entry**: in the body context, function `j` has its width's type. -/
theorem bodyOf_func (fs : List (String × LCFn)) (f : LCFn) (j : Nat) (w : IntType)
    (hj : (fs.map fun q => q.2.t)[j]? = some w) : (bodyOf fs f).funcs[j]? = some (dOf w) := by
  rw [bodyOf_funcs, fdts, List.getElem?_map]
  rw [List.getElem?_map] at hj
  cases h : fs[j]? with
  | none => rw [h] at hj; cases hj
  | some q => rw [h] at hj; cases hj; rfl

theorem funcOfDef_dOf (w : IntType) : ∃ ps rs : Ty (.list .val),
    funcOfDef? (dOf w) = some (ps, rs) ∧
    ps.toList = [Ty.num (.int w), Ty.num (.int w)] ∧ rs.toList = [Ty.num (.int w)] := by
  cases w <;>
    exact ⟨_, _, by with_unfolding_all rfl, by with_unfolding_all rfl, by with_unfolding_all rfl⟩

/-! ## Trees and writes -/

/-- **Every well-typed tree is reified**, in any context whose locals below `n` have its width
and whose function `j` has the type of its width `ws[j]`. -/
theorem reifies_tree (C : Context) (ws : List IntType) (t : IntType) (n : Nat) (hn : n < 2 ^ 32)
    (hws : ws.length < 2 ^ 32) (hloc : ∀ k, k < n → C.locals[k]? = some ⟨.set, Ty.num (.int t)⟩)
    (hfun : ∀ (j : Nat) (w : IntType), ws[j]? = some w → C.funcs[j]? = some (dOf w)) :
    ∀ c : LCTree t n, c.callsOk ws = true → Reifies C c.code (.int t) (treeTerm c) c.wax
  | .local k, _ => by
    have hk : k.val < 2 ^ 32 := by omega
    have h := reifies_local C k.val hk (.int t) (hloc k.val k.isLt)
    simp only [LCTree.code, treeTerm, LCTree.wax, idx_eq k.val hk]
    exact h
  | .lit b, _ => reifies_int C t b
  | .bin o a b, h => by
    simp only [LCTree.callsOk, Bool.and_eq_true] at h
    exact reifies_bin o (reifies_tree C ws t n hn hws hloc hfun a h.1)
      (reifies_tree C ws t n hn hws hloc hfun b h.2)
  | .call j a b, h => by
    simp only [LCTree.callsOk, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hj, ha⟩, hb⟩ := h
    have hjl : j < 2 ^ 32 := by have := (List.getElem?_eq_some_iff.mp hj).1; omega
    obtain ⟨ps, rs, hd, hps, hrs⟩ := funcOfDef_dOf t
    let ra : Reified C :=
      ⟨a.code, .int t, treeTerm a, a.wax, reifies_tree C ws t n hn hws hloc hfun a ha⟩
    let rb : Reified C :=
      ⟨b.code, .int t, treeTerm b, b.wax, reifies_tree C ws t n hn hws hloc hfun b hb⟩
    have hf : C.funcs[(⟨Convert.idx j⟩ : Idx .func).toNat]? = some (dOf t) := by
      rw [idx_toNat j hjl]; exact hfun j t hj
    have h := reifies_call C ⟨Convert.idx j⟩ (dOf t) ps rs (.int t) hf hd [ra, rb]
      (by rw [hps]; rfl) hrs
    have hcode : callCode ⟨Convert.idx j⟩ [ra, rb] = (LCTree.call j a b).code := by
      simp [callCode, LCTree.code, ra, rb]
    have hterm : callTerm ⟨Convert.idx j⟩ [ra, rb] = treeTerm (LCTree.call j a b) := rfl
    have hwax : reifiedCallWax ⟨Convert.idx j⟩ [ra, rb] = (LCTree.call j a b).wax := by
      simp only [reifiedCallWax, LCTree.wax, List.map_cons, List.map_nil, ra, rb]
      show Convert.mk (.call (Convert.mk (.get (Convert.ident (Convert.funcName
        (⟨Convert.idx j⟩ : Idx .func).toNat)))) _) = _
      rw [idx_toNat j hjl]
    rw [hcode, hterm, hwax] at h
    exact h


/-- **A well-typed write is a statement** `x_k = a`, writing `k`. -/
theorem reifies_set (C : Context) (ws : List IntType) (t : IntType) (n : Nat) (hn : n < 2 ^ 32)
    (hws : ws.length < 2 ^ 32) (hloc : ∀ k, k < n → C.locals[k]? = some ⟨.set, Ty.num (.int t)⟩)
    (hfun : ∀ (j : Nat) (w : IntType), ws[j]? = some w → C.funcs[j]? = some (dOf w))
    (w : Fin n × LCTree t n) (hw : w.2.callsOk ws = true) :
    ReifiesS C (w.2.code ++ [.localSet ⟨Convert.idx w.1.val⟩]) ([] ++ [w.1.val]) (setTerm w) []
      (setWax w.1.val w.2.wax) := by
  have hk : w.1.val < 2 ^ 32 := by omega
  have ht : (⟨Convert.idx w.1.val⟩ : LocalIdx).toNat = w.1.val := Nat.mod_eq_of_lt hk
  have hl : C.locals[(⟨Convert.idx w.1.val⟩ : LocalIdx).toNat]? = some ⟨.set, Ty.num (.int t)⟩ := by
    rw [ht]; exact hloc _ w.1.isLt
  have h := reifiesS_set ⟨Convert.idx w.1.val⟩ hl
    (reifiesW_of_reifiesP (reifiesP_of_reifies (reifies_tree C ws t n hn hws hloc hfun w.2 hw)))
  rw [ht] at h
  exact h

/-- The writes of a body, as reified statements in order. -/
theorem reifies_sets (C : Context) (ws : List IntType) (t : IntType) (n : Nat) (hn : n < 2 ^ 32)
    (hws : ws.length < 2 ^ 32) (hloc : ∀ k, k < n → C.locals[k]? = some ⟨.set, Ty.num (.int t)⟩)
    (hfun : ∀ (j : Nat) (w : IntType), ws[j]? = some w → C.funcs[j]? = some (dOf w)) :
    ∀ l : List (Fin n × LCTree t n), (∀ w ∈ l, w.2.callsOk ws = true) →
      ∃ ss : List (ReifiedS C),
        ss.flatMap (·.code) = l.flatMap (fun w => w.2.code ++ [.localSet ⟨Convert.idx w.1.val⟩]) ∧
        ss.map (·.term) = l.map setTerm ∧
        ss.flatMap (fun s => s.pre ++ [s.wax]) = l.map (fun w => setWax w.1.val w.2.wax)
  | [], _ => ⟨[], rfl, rfl, rfl⟩
  | w :: l, h => by
    obtain ⟨ss, h1, h2, h3⟩ := reifies_sets C ws t n hn hws hloc hfun l fun x hx =>
      h x (List.mem_cons_of_mem w hx)
    refine ⟨⟨_, _, _, _, _, reifies_set C ws t n hn hws hloc hfun w (h w List.mem_cons_self)⟩ :: ss,
      ?_, ?_, ?_⟩
    · simp [h1]
    · simp [h2]
    · simp [h3]

/-! ## Bodies -/

theorem checkSeq_nil (C : Context) (t : IntType) :
    (checkSeq atomC tyOkC C [Ty.num (.int t)] false (some [Ty.num (.int t)]) []).isSome = true := by
  cases t <;> with_unfolding_all rfl

/-- **Each body**: production validation succeeds, the fold gives `lcTerms f`, and the forest
converts to `lcStmts f`. -/
theorem body_lc (fs : List (String × LCFn)) (hlen : fs.length < 2 ^ 32) (f : LCFn)
    (hc : f.callsOk (fs.map fun q => q.2.t) = true) :
    (checkSeq atomC tyOkC (bodyOf fs f) [] false (some [Ty.num (.int f.t)]) (lcCode f)).isSome ∧
    Fold.fold Stack.oracle (⟨bodyOf fs f, [], false⟩ : Stack.State) (lcCode f) = lcTerms f ∧
    ∀ (tys : List SubType) (d : Nat), Convert.forest tys d (lcTerms f) = .ok (lcStmts f, []) := by
  simp only [LCFn.callsOk, Bool.and_eq_true, List.all_eq_true] at hc
  obtain ⟨hwr, he⟩ := hc
  have hn : 2 + f.nl < 2 ^ 32 := f.bounded
  have hws : (fs.map fun q => q.2.t).length < 2 ^ 32 := by rw [List.length_map]; exact hlen
  have hloc := bodyOf_loc fs f
  have hfun := bodyOf_func fs f
  have hr := reifiesW_of_reifiesP (reifiesP_of_reifies
    (reifies_tree (bodyOf fs f) _ f.t _ hn hws hloc hfun f.e he))
  obtain ⟨ss, h1, h2, h3⟩ := reifies_sets (bodyOf fs f) _ f.t _ hn hws hloc hfun f.ws hwr
  obtain ⟨hck, hf, hfo, hcv⟩ := forest_seq ss hr
  refine ⟨?_, ?_, fun tys d => ?_⟩
  · have := hck [] (some [Ty.num (.int f.t)]) []
    rw [h1, List.append_nil] at this
    simp only [lcCode]
    rw [this, withWrites, Option.isSome_map]
    exact checkSeq_nil _ _
  · show Fold.forest (Fold.foldSeq Stack.oracle ⟨bodyOf fs f, [], false⟩ [] (lcCode f)) = _
    simp only [lcCode]
    rw [← h1, hf, hfo, h2]
    rfl
  · rw [lcTerms, ← h2, hcv, h3, List.append_nil]
    rfl


theorem callsOk_mem (fs : List (String × LCFn)) (h : lcCallsOk fs = true) (p : String × LCFn)
    (hp : p ∈ fs) : p.2.callsOk (fs.map fun q => q.2.t) = true := by
  unfold lcCallsOk at h
  exact List.all_eq_true.mp h p hp

/-! ## Validation -/

theorem localsCheck_rep (C : Context) (t : IntType) (nl : Nat) :
    localsCheck? tyOkC C (List.replicate nl (.num (.int t))) =
      some (List.replicate nl ⟨.set, Ty.num (.int t)⟩) := by
  have h := localsCheck_nums C (List.replicate nl (.int t))
  simpa [List.map_replicate] using h

theorem funcCheck_eq (C : Context) (t : IntType) (nl : Nat) (code : List Instr)
    (hty : C.type? (tyIdx t) = some (dOf t)) :
    funcCheck tyOkC exprC C (Func.mk (tyIdx t) (List.replicate nl (.num (.int t))) code) (dOf t) =
      exprC (C.funcBody [Ty.num (.int t), Ty.num (.int t)] [Ty.num (.int t)]
        (List.replicate nl ⟨.set, Ty.num (.int t)⟩)) code [Ty.num (.int t)] := by
  unfold funcCheck
  have hl : localsCheck? tyOkC C
      (Func.mk (tyIdx t) (List.replicate nl (.num (.int t))) code : Func).locals =
      some (List.replicate nl ⟨.set, Ty.num (.int t)⟩) := localsCheck_rep C t nl
  simp only [hty, ↓reduceIte, hl]
  cases t <;> with_unfolding_all rfl

theorem exprC_of (C : Context) (t : IntType) (code : List Instr)
    (h : (checkSeq atomC tyOkC C [] false (some [Ty.num (.int t)]) code).isSome) :
    exprC C code [Ty.num (.int t)] = true := by
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp h
  unfold exprC checkExpr?
  rw [hr]
  cases t <;> with_unfolding_all rfl

theorem funcCheck_lc (fs : List (String × LCFn)) (hlen : fs.length < 2 ^ 32) (f : LCFn)
    (hc : f.callsOk (fs.map fun q => q.2.t) = true) :
    funcCheck tyOkC exprC (ctxOf fs) (lcFunc f) (dOf f.t) = true := by
  rw [lcFunc, funcCheck_eq (ctxOf fs) f.t f.nl (lcCode f) (type_ctx fs f.t)]
  exact exprC_of _ _ _ (body_lc fs hlen f hc).1

theorem allPairs_lc (C : Context) : ∀ (l : List (String × LCFn)),
    (∀ p ∈ l, funcCheck tyOkC exprC C (lcFunc p.2) (dOf p.2.t) = true) →
      allPairs (funcCheck tyOkC exprC C) (l.map fun p => lcFunc p.2) (fdts l) = true
  | [], _ => rfl
  | p :: ps, h => by
    simp only [List.map_cons, fdts, allPairs, h p List.mem_cons_self, Bool.true_and]
    exact allPairs_lc C ps fun q hq => h q (List.mem_cons_of_mem p hq)

theorem globals_nil (fs : List (String × LCFn)) :
    defaultCheckers.globals? (moduleCtx' (lcMod fs) dts2 [] (fdts fs)) [] = some [] := by
  with_unfolding_all rfl

theorem funcs_len (fs : List (String × LCFn)) : (ctxOf fs).funcs.length = fs.length := by
  simp [ctxOf, moduleCtx, moduleCtx', CExternType.funcs, fdts]

theorem validate_lc (fs : List (String × LCFn)) (hlen : fs.length < 2 ^ 32)
    (hnd : (fs.map Prod.fst).Nodup) (hcalls : lcCallsOk fs = true) :
    (validate? (lcMod fs)).isSome := by
  have ht : (lcMod fs).types = types2 := rfl
  have hex : (lcMod fs).exports = expOf fs := rfl
  obtain ⟨xs, hxs⟩ :=
    Option.isSome_iff_exists.mp (exports_isSome_of fs (ctxOf fs) (funcs_len fs) hlen)
  have hfunc : defaultCheckers.func = funcCheck tyOkC exprC := rfl
  unfold validate? checkModule?
  have himp : (lcMod fs).imports = [] := rfl
  have htags : (lcMod fs).tags = [] := rfl
  have hglob : (lcMod fs).globals = [] := rfl
  have htab : (lcMod fs).tables = [] := rfl
  have hmem : (lcMod fs).memories = [] := rfl
  have hdata : (lcMod fs).data = [] := rfl
  have helems : (lcMod fs).elems = [] := rfl
  have hstart : (lcMod fs).start = none := rfl
  have hctx : moduleCtx (lcMod fs) (moduleCtx' (lcMod fs) dts2 [] (fdts fs))
      [] [] [] [] [] = ctxOf fs := rfl
  have hall := allPairs_lc (ctxOf fs) fs fun p hp =>
    funcCheck_lc fs hlen p.2 (callsOk_mem fs hcalls p hp)
  rw [← funcs_lcMod] at hall
  simp only [ht, types_eq, Option.bind_eq_bind, Option.bind_some, himp, List.mapM_nil,
    Option.pure_def, fdts_eq, htags, htab, hmem, hdata, helems, hstart,
    List.map_nil, hfunc, List.all_nil, Option.all_none, allPairs, Bool.and_true, Bool.true_and]
  rw [hglob, globals_nil]
  simp only [Option.bind_some, hctx, hall, ite_true, hex, hxs, names_expOf, hnd]
  rfl


/-! ## Fold -/

theorem funcState_eq (C : Context) (t : IntType) (nl : Nat) (code : List Instr)
    (hty : C.type? (tyIdx t) = some (dOf t)) :
    Stack.funcState? C (Func.mk (tyIdx t) (List.replicate nl (.num (.int t))) code) =
      some ⟨C.funcBody [Ty.num (.int t), Ty.num (.int t)] [Ty.num (.int t)]
        (List.replicate nl ⟨.set, Ty.num (.int t)⟩), [], false⟩ := by
  have hl : localsCheck? tyOkC C
      (Func.mk (tyIdx t) (List.replicate nl (.num (.int t))) code : Func).locals =
      some (List.replicate nl ⟨.set, Ty.num (.int t)⟩) := localsCheck_rep C t nl
  unfold Stack.funcState?
  simp only [hty, Option.bind_eq_bind, Option.bind_some, hl]
  cases t <;> with_unfolding_all rfl

theorem foldFunc_lc (fs : List (String × LCFn)) (hlen : fs.length < 2 ^ 32) (f : LCFn)
    (hc : f.callsOk (fs.map fun q => q.2.t) = true) :
    Stack.foldFunc? (ctxOf fs) (lcFunc f) = some (lcTerms f) := by
  have hf := (body_lc fs hlen f hc).2.1
  simp only [Stack.foldFunc?, lcFunc, funcState_eq (ctxOf fs) f.t f.nl (lcCode f) (type_ctx fs f.t),
    Option.map_some]
  exact congrArg some hf

theorem mapM_foldFunc (C : Context) : ∀ (l : List (String × LCFn)),
    (∀ p ∈ l, Stack.foldFunc? C (lcFunc p.2) = some (lcTerms p.2)) →
      (l.map fun p => lcFunc p.2).mapM (Stack.foldFunc? C) = some (l.map fun p => lcTerms p.2)
  | [], _ => rfl
  | p :: ps, h => by
    simp only [List.map_cons, List.mapM_cons, h p List.mem_cons_self,
      mapM_foldFunc C ps fun q hq => h q (List.mem_cons_of_mem p hq)]
    rfl

theorem moduleContext_lc (fs : List (String × LCFn)) :
    Stack.moduleContext? (lcMod fs) = some (ctxOf fs) := by
  have ht : (lcMod fs).types = types2 := rfl
  have himp : (lcMod fs).imports = [] := rfl
  have htags : (lcMod fs).tags = [] := rfl
  have hglob : (lcMod fs).globals = [] := rfl
  have htab : (lcMod fs).tables = [] := rfl
  have helems : (lcMod fs).elems = [] := rfl
  unfold Stack.moduleContext?
  simp only [ht, types_eq, Option.bind_eq_bind, Option.bind_some, himp, List.mapM_nil,
    Option.pure_def, fdts_eq, htags, htab, helems, List.map_nil]
  rw [hglob, globals_nil]
  rfl

theorem foldModule_lc (fs : List (String × LCFn)) (hlen : fs.length < 2 ^ 32)
    (hcalls : lcCallsOk fs = true) :
    Stack.foldModule? (lcMod fs) = some (fs.map fun p => lcTerms p.2) := by
  unfold Stack.foldModule?
  rw [moduleContext_lc]
  exact mapM_foldFunc (ctxOf fs) fs fun p hp =>
    foldFunc_lc fs hlen p.2 (callsOk_mem fs hcalls p hp)

/-! ## Fields -/

theorem funcTypeOf_lc (fs : List (String × LCFn)) (t : IntType) :
    Convert.funcTypeOf (lcMod fs) (tyIdx t) =
      .ok ⟨[.num (.int t), .num (.int t)], [.num (.int t)]⟩ := by
  cases t <;> with_unfolding_all rfl

theorem funcType_lc (t : IntType) :
    Convert.funcType ⟨[.num (.int t), .num (.int t)], [.num (.int t)]⟩
        (some ((List.range 2).map Convert.localName)) =
      .ok ⟨[Convert.L (some (Convert.ident (Convert.localName 0)), Convert.numType (.int t)),
        Convert.L (some (Convert.ident (Convert.localName 1)), Convert.numType (.int t))],
        [Convert.numType (.int t)]⟩ := by
  cases t <;> rfl

/-- The declaration production writes for a declared local `(t, j)` after `np` parameters (for a
numeric `t`). -/
def declOf (np : Nat) (x : ValType × Nat) : Wax.Full.Instr Wax.Full.Loc :=
  match x.1 with
  | .num t => Convert.mk (.let_ [(some (Convert.ident (Convert.localName (np + x.2))),
      some (Convert.numType t))] none)
  | _ => Convert.hole

/-- **The declarations are `DStmt.decl`**: `let x_{2+j}: T` for `j < nl`. -/
theorem decls_eq (t : IntType) (nl : Nat) :
    (List.replicate nl (ValType.num (.int t))).zipIdx.map (declOf 2) =
      (List.range nl).map fun j => (DStmt.decl (2 + j)).wax t := by
  apply List.ext_getElem
  · simp
  · intro n h1 h2
    simp [declOf, DStmt.wax, List.getElem_zipIdx]

theorem tyIdx_toNat (t : IntType) : (tyIdx t).toNat = tyNum t := by
  cases t <;> rfl

theorem funcField_lc (fs : List (String × LCFn)) (hlen : fs.length < 2 ^ 32)
    (hcalls : lcCallsOk fs = true) (p : String × LCFn) (i : Nat) (hpi : (p, i) ∈ fs.zipIdx) :
    Convert.funcField (lcMod fs) i (lcFunc p.2) (lcTerms p.2) = .ok (lcFnField i p.2 p.1) := by
  have hexp := exportAttrs_of fs (lcMod fs) rfl hlen p i hpi
  have hstart : Convert.startAttrs (lcMod fs) i = [] := rfl
  have hc := callsOk_mem fs hcalls p (List.fst_mem_of_mem_zipIdx hpi)
  have hfor := (body_lc fs hlen p.2 hc).2.2 (lcMod fs).typeDefinitions 1
  unfold Convert.funcField
  simp only [show (lcFunc p.2).type = tyIdx p.2.t from rfl, funcTypeOf_lc, bind, Except.bind,
    List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd, funcType_lc, pure,
    Except.pure, hfor, hexp, hstart, List.append_nil, List.contains_nil]
  rw [mapM_ok (G := declOf 2)]
  · rw [show (lcFunc p.2).locals = List.replicate p.2.nl (.num (.int p.2.t)) from rfl, decls_eq,
      tyIdx_toNat]
    simp only [lcFnField, lcWax, lcStmts, List.append_assoc]
    rfl
  · intro x hx
    rw [show (lcFunc p.2).locals = List.replicate p.2.nl (.num (.int p.2.t)) from rfl] at hx
    obtain ⟨y, j⟩ := x
    have hy : y = .num (.int p.2.t) := List.eq_of_mem_replicate (List.fst_mem_of_mem_zipIdx hx)
    subst hy
    rfl

theorem funcs_lc (fs : List (String × LCFn)) (hlen : fs.length < 2 ^ 32)
    (hcalls : lcCallsOk fs = true) :
    (((lcMod fs).funcs.zip (fs.map fun p => lcTerms p.2)).zipIdx.mapM
      fun (x : (Func × List Fold.Term) × Nat) =>
        Convert.funcField (lcMod fs) (0 + x.2) x.1.1 x.1.2) =
      .ok (fs.zipIdx.map fun (p, i) => lcFnField i p.2 p.1) := by
  have hz : (lcMod fs).funcs.zip (fs.map fun p => lcTerms p.2) =
      fs.map fun p => (lcFunc p.2, lcTerms p.2) := by
    rw [funcs_lcMod]
    exact List.zip_map'
  rw [hz, List.zipIdx_map, List.mapM_map]
  apply mapM_ok
  intro x hx
  obtain ⟨p, i⟩ := x
  simp only [Function.comp, Prod.map, id, Nat.zero_add]
  exact funcField_lc fs hlen hcalls p i hx

/-! ## The module -/

theorem decompile_lcMod (fs : List (String × LCFn)) (hlen : fs.length < 2 ^ 32)
    (hnd : (fs.map Prod.fst).Nodup) (hcalls : lcCallsOk fs = true) :
    Convert.decompile (lcMod fs) = .ok (lcAst fs) := by
  obtain ⟨v, hv⟩ := Input.ofModule_ok_iff.mpr
    (validate?_isSome_iff.mp (validate_lc fs hlen hnd hcalls))
  have hnfi : (lcMod fs).importedFunctions = [] := rfl
  have himp : (lcMod fs).imports = [] := rfl
  have hglob : (lcMod fs).globals = [] := rfl
  have hstart : (lcMod fs).start = none := rfl
  have hfl : (lcMod fs).funcs.length = fs.length := by simp [lcMod]
  have hlow := loweredExports_of fs (lcMod fs) himp hglob hfl rfl hlen
  have htypes : (lcMod fs).types.zipIdx.mapM (fun (r, i) => Convert.typeField i r) =
      .ok [binTypeField .i32, binTypeField .i64] := by
    with_unfolding_all rfl
  have hmem : (lcMod fs).memories = [] := rfl
  have hempty : ((lcMod fs).tables.isEmpty &&
      (lcMod fs).data.isEmpty && (lcMod fs).elems.isEmpty &&
      (lcMod fs).tags.isEmpty) = true := rfl
  unfold Convert.decompile
  simp only [hv, foldModule_lc fs hlen hcalls, hnfi, himp, hglob, hstart, List.length_nil,
    List.filter_nil, hlow, beq_self_eq_true, htypes, hempty,
    hmem, List.zipIdx_nil, List.map_nil, List.append_nil]
  simp only [bind, Except.bind, pure, Except.pure, List.foldlM_nil, List.mapM_nil]
  rw [funcs_lc fs hlen hcalls]
  rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.LCallDecompileP
