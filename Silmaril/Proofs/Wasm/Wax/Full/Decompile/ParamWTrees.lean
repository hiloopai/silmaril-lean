module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.WTrees.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamBodies
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamWrites

@[expose] public section

/-! # Proofs: production decompile of modules whose bodies write locals before their value

The module is `bfnMod` of the functions as `BFn`s (`wtreesModL_eq`, `wtreesAstL_eq`). So the
module theorem is the generic `decompile_bfns` / `validate_bfns` of `ParamBodies`, given
`BodyOk` for each body:
* **Writes** (`reifies_set`, `reifies_sets`). A well-typed write `(k, e)` is `reifiesS_set` on
  the tree's `ReifiesP` (`reifies_etreeIn`), in any context whose locals are the function's
  parameters and declared locals, all `set`. Local `k` exists by the partition (`setOk`), so it
  is `⟨.set, num t⟩`, and `k < 2 ^ 32` by `wlocalsBoundedL`.
* **Body** (`wbody_facts`). `forest_seq` composes the writes with the value
  (`reifiesW_of_reifiesP`):
  - production validation succeeds and records the writes in order;
  - the fold gives one arity-0 entry per write, then the value;
  - the forest converts to `WFnL.stmts`.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.WTreesP

open Silmaril.Wasm Silmaril.Wasm.Validation Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ReifyP
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumSigP
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.WritesP
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.BodiesP (BodyOk bodyOf bodyOf_local
  bodyOf_func decompile_bfns validate_bfns)
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ETreesP (idx_eq localTy_eq reifies_etreeIn)

/-- The functions without their writes, for the signature list of `reifies_etreeIn`. -/
def toEs (fs : List (String × WFnL)) : List (String × EFnL) := fs.map fun p => (p.1, p.2.toE)

theorem sigs_toEs (fs : List (String × WFnL)) : efnSigsL (toEs fs) = wfnSigsL fs := by
  simp [efnSigsL, wfnSigsL, toEs, WFnL.toE]

/-- The fold tree of a write `(k, e)`. -/
def setTerm (w : Nat × ETree) : Fold.Term :=
  .node (Fold.head (.localSet ⟨Convert.idx w.1⟩)) 0 [w.2.term] []

/-- The body forest: one tree per write, then the value. -/
def wterms (f : WFnL) : List Fold.Term := f.sets.map setTerm ++ [f.body.term]

/-- A function as a `BFn`. -/
def toB (f : WFnL) : BFn := ⟨f.sig, f.locals, f.code, wterms f, f.stmts⟩

/-- The functions as `BFn`s. -/
def toBs (fs : List (String × WFnL)) : List (String × BFn) := fs.map fun p => (p.1, toB p.2)

theorem sigs_toBs (fs : List (String × WFnL)) : bfnSigs (toBs fs) = wfnSigsL fs := by
  simp [bfnSigs, wfnSigsL, toBs, toB]

theorem wtreesModL_eq (fs : List (String × WFnL)) : wtreesModL fs = bfnMod (toBs fs) := by
  simp [wtreesModL, bfnMod, toBs, toB, List.zipIdx_map, Function.comp_def]

theorem wtreesAstL_eq (fs : List (String × WFnL)) : wtreesAstL fs = bfnAst (toBs fs) := by
  simp [wtreesAstL, bfnAst, toBs, toB, List.zipIdx_map, wtreeFnFieldL, bfnField,
    Function.comp_def]

/-! ## Writes and bodies -/

/-- **A well-typed write is a statement**, in any context with the function's locals (all set)
and the module's function table: the tree's prefix, then `x_k = w`, writing `[k]`. -/
theorem reifies_set (fs : List (String × WFnL)) (hlen : fs.length < 2 ^ 32) (f : WFnL)
    (hps : (f.sig.1 ++ f.locals).length < 2 ^ 32) (C : Context)
    (hloc : ∀ k : Nat,
      C.locals[k]? = ((f.sig.1 ++ f.locals)[k]?).map fun nt => (⟨.set, Ty.num nt⟩ : LocalType))
    (hfun : ∀ j : Nat, C.funcs[j]? = ((efnSigsL (toEs fs))[j]?).map sigDef) (w : Nat × ETree)
    (hw : setOk f.sig.1 f.locals (wfnSigsL fs) w = true) :
    ReifiesS C (setCode w) [w.1] (setTerm w) w.2.pw.1 (setWax w.1 w.2.pw.2) := by
  obtain ⟨k, e⟩ := w
  unfold setOk at hw
  split at hw
  · rename_i t ht
    have he : e.ty? (f.sig.1 ++ f.locals) (efnSigsL (toEs fs)) = some t := by
      rw [sigs_toEs]; simpa using hw
    rw [localTy_eq] at ht
    have hk : k < 2 ^ 32 := by have := (List.getElem?_eq_some_iff.mp ht).1; omega
    have hl : C.locals[(⟨⟨k, hk⟩⟩ : LocalIdx).toNat]? = some ⟨.set, Ty.num t⟩ := by
      show C.locals[k]? = _
      rw [hloc, ht]; rfl
    have hr := reifies_etreeIn (toEs fs) (by simpa [toEs] using hlen) _ hps C hloc hfun e t he
    have := reifiesS_set ⟨⟨k, hk⟩⟩ hl (reifiesW_of_reifiesP hr)
    simp only [setCode, setTerm, idx_eq k hk]
    exact this
  · cases hw

/-- The writes of a function, as reified statements in order. -/
theorem reifies_sets (fs : List (String × WFnL)) (hlen : fs.length < 2 ^ 32) (f : WFnL)
    (hps : (f.sig.1 ++ f.locals).length < 2 ^ 32) (C : Context)
    (hloc : ∀ k : Nat,
      C.locals[k]? = ((f.sig.1 ++ f.locals)[k]?).map fun nt => (⟨.set, Ty.num nt⟩ : LocalType))
    (hfun : ∀ j : Nat, C.funcs[j]? = ((efnSigsL (toEs fs))[j]?).map sigDef) :
    ∀ ws : List (Nat × ETree), (∀ w ∈ ws, setOk f.sig.1 f.locals (wfnSigsL fs) w = true) →
      ∃ ss : List (ReifiedS C), ss.flatMap (·.code) = ws.flatMap setCode ∧
        ss.flatMap (·.ws) = ws.map (·.1) ∧ ss.map (·.term) = ws.map setTerm ∧
        ss.flatMap (fun s => s.pre ++ [s.wax]) = ws.flatMap setStmts
  | [], _ => ⟨[], rfl, rfl, rfl, rfl⟩
  | w :: ws, h => by
    obtain ⟨ss, h1, h2, h3, h4⟩ := reifies_sets fs hlen f hps C hloc hfun ws fun x hx =>
      h x (List.mem_cons_of_mem w hx)
    refine ⟨⟨_, _, _, _, _, reifies_set fs hlen f hps C hloc hfun w (h w List.mem_cons_self)⟩ ::
      ss, ?_, ?_, ?_, ?_⟩
    · simp [h1]
    · simp [h2]
    · simp [h3]
    · simp only [List.flatMap_cons, h4]; rfl

/-- **Each body is `BodyOk`**: production validation succeeds, the fold gives one arity-0 entry
per write then the value, and the forest converts to `WFnL.stmts`. -/
theorem wbody_facts (fs : List (String × WFnL)) (hlen : fs.length < 2 ^ 32)
    (hb : wlocalsBoundedL fs) (htys : wtypesOkL fs = true) (p : String × WFnL) (hm : p ∈ fs) :
    BodyOk (toBs fs) (toB p.2) := by
  have hps : (p.2.sig.1 ++ p.2.locals).length < 2 ^ 32 := by
    rw [List.length_append]; exact hb p hm
  have hall := List.all_eq_true.mp htys p hm
  simp only [Bool.and_eq_true, beq_iff_eq] at hall
  obtain ⟨hsets, hty⟩ := hall
  let C := bodyOf (toBs fs) (toB p.2)
  have hloc := bodyOf_local (toBs fs) (toB p.2)
  have hfun : ∀ j : Nat, C.funcs[j]? = ((efnSigsL (toEs fs))[j]?).map sigDef := by
    intro j; rw [bodyOf_func, sigs_toBs, sigs_toEs]
  have he : p.2.body.ty? (p.2.sig.1 ++ p.2.locals) (efnSigsL (toEs fs)) = some p.2.sig.2 := by
    rw [sigs_toEs]; exact hty
  have hr := reifiesW_of_reifiesP (reifies_etreeIn (toEs fs) (by simpa [toEs] using hlen) _ hps
    C hloc hfun p.2.body p.2.sig.2 he)
  obtain ⟨ss, h1, h2, h3, h4⟩ := reifies_sets fs hlen p.2 hps C hloc hfun p.2.sets
    (fun w hw => List.all_eq_true.mp hsets w hw)
  obtain ⟨hc, hf, hfo, hcv⟩ := forest_seq ss hr
  refine ⟨?_, ?_, fun tys d => ?_⟩
  · have := hc [] (some (nums [p.2.sig.2]).toList) []
    rw [h1, List.append_nil] at this
    show (checkSeq atomC tyOkC C [] false (some (nums [p.2.sig.2]).toList) p.2.code).isSome
    rw [WFnL.code, this, toList_nums]
    simp only [List.map_cons, List.map_nil, List.nil_append, checkSeq, endPad, Bool.false_eq_true,
      ↓reduceIte, List.replicate_zero, resOk_num, Bool.and_true]
    have hs : resSub C.toTypeCtx [Ty.num p.2.sig.2] [Ty.num p.2.sig.2] = true :=
      resSub_num _ [p.2.sig.2]
    simp [hs, withWrites]
  · show Fold.forest (Fold.foldSeq Stack.oracle ⟨C, [], false⟩ [] p.2.code) = wterms p.2
    rw [WFnL.code, ← h1, hf, hfo, h3]
    rfl
  · show Convert.forest tys d (wterms p.2) = .ok (p.2.stmts, [])
    rw [wterms, ← h3, hcv, h4]
    simp [WFnL.stmts, ETree.stmts, List.append_assoc]

/-! ## The module -/

theorem validate_wtrees (fs : List (String × WFnL)) (hlen : fs.length < 2 ^ 32)
    (hnd : (fs.map Prod.fst).Nodup) (hb : wlocalsBoundedL fs) (htys : wtypesOkL fs = true) :
    (validate? (wtreesModL fs)).isSome := by
  rw [wtreesModL_eq]
  refine validate_bfns (toBs fs) (by simpa [toBs] using hlen) (by simpa [toBs, Function.comp_def] using hnd) ?_
  intro q hq
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
  exact wbody_facts fs hlen hb htys p hp

theorem decompile_wtrees (fs : List (String × WFnL)) (hlen : fs.length < 2 ^ 32)
    (hnd : (fs.map Prod.fst).Nodup) (hb : wlocalsBoundedL fs) (htys : wtypesOkL fs = true) :
    Convert.decompile (wtreesModL fs) = .ok (wtreesAstL fs) := by
  rw [wtreesModL_eq, wtreesAstL_eq]
  refine decompile_bfns (toBs fs) (by simpa [toBs] using hlen) (by simpa [toBs, Function.comp_def] using hnd) ?_
  intro q hq
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
  exact wbody_facts fs hlen hb htys p hp

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.WTreesP
