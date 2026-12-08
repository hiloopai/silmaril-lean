module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.ETrees.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamReify
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamNumSig
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamFuncExports

@[expose] public section

/-! # Proofs: production decompile of every numeric-signature module with direct calls

* **Type section and function table.** Production `types?` returns `sigs.map sigDef`
  (`types_sigs`). Function `i` has type index `i`, so the function table is the same list
  (`fdts_eq`). The module context `ctxOf fs` is that of `Stack.moduleContext?` and `checkModule?`.
* **Body context.** Function `f`'s body context is `bodyOf fs f`. Production `funcCheck` and
  `funcState?` build it from `expand_sig` and `localsCheck_nums`: the module context with the
  parameters, then the declared locals (all set), and result `[f.sig.2]`. In it, local `k` is
  local `k` of `params ++ locals` (`bodyOf_local`, the partition `localTy_eq`), and function `j`
  has `sigDef sigs[j]` (`bodyOf_func`).
* **Declarations.** Production `funcField` writes `declsOf np locals` before the body
  (`declOf`, `declsOf_eq`).
* **Reification** (`reifies_etree`, mutual with `reifies_etrees` for operand lists): locals by
  `reifies_local`, constants by `reifies_int`, operators by `reifies_bin`, calls by
  `reifies_call`. Typing (`ty?`) supplies every lookup.
* **Module.** Validation, fold and fields follow from the reification; exports use
  `ParamFuncExports`.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ETreesP

open Silmaril.Wasm Silmaril.Wasm.Validation Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.FuncExports
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ReifyP
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumSigP

/-- The defined types, which are also the function table. -/
def dts (fs : List (String × EFnL)) : List DefType := (efnSigsL fs).map sigDef

def ctxOf (fs : List (String × EFnL)) : Context :=
  moduleCtx (etreesModL fs) (moduleCtx' (etreesModL fs) (dts fs) [] (dts fs)) [] [] [] [] []

/-- The body context of function `f`: its parameters, then its declared locals (all set). -/
def bodyOf (fs : List (String × EFnL)) (f : EFnL) : Context :=
  (ctxOf fs).funcBody (nums f.sig.1).toList (nums [f.sig.2]).toList
    (f.locals.map fun nt => ⟨.set, Ty.num nt⟩)

theorem idx_eq (k : Nat) (h : k < 2 ^ 32) : (Convert.idx k : Fin (2 ^ 32)) = ⟨k, h⟩ :=
  Fin.ext (Nat.mod_eq_of_lt h)

/-- **The local index partition**: in the body context, local `k` is parameter `k` when
`k < np`, and declared local `k - np` otherwise, i.e. local `k` of `params ++ locals`. -/
theorem localTy_eq (ps ls : List NumType) (k : Nat) : localTy? ps ls k = (ps ++ ls)[k]? := by
  unfold localTy?
  split
  · rename_i h; rw [List.getElem?_append_left h]
  · rename_i h; rw [List.getElem?_append_right (by omega)]

theorem bodyOf_local (fs : List (String × EFnL)) (f : EFnL) (k : Nat) :
    (bodyOf fs f).locals[k]? = ((f.sig.1 ++ f.locals)[k]?).map fun nt => ⟨.set, Ty.num nt⟩ := by
  simp only [bodyOf, Context.funcBody, toList_nums, List.map_map]
  rw [← List.getElem?_map, List.map_append]
  rfl

/-- Production `localsCheck?` on declared numeric locals: every one is defaultable, so it is
`set`. -/
theorem localsCheck_nums (C : Context) : ∀ ls : List NumType,
    localsCheck? tyOkC C (ls.map ValType.num) = some (ls.map fun nt => ⟨.set, Ty.num nt⟩)
  | [] => rfl
  | t :: ls => by
    have h1 : localCheck? tyOkC C (ValType.num t) = some ⟨.set, Ty.num t⟩ := by
      cases t with
      | int t => cases t <;> rfl
      | float t => cases t <;> rfl
    simp only [List.map_cons, localsCheck?, h1, localsCheck_nums C ls, Option.bind_eq_bind,
      Option.bind_some]
    rfl

theorem ctx_funcs (fs : List (String × EFnL)) : (ctxOf fs).funcs = dts fs := by
  simp [ctxOf, moduleCtx, moduleCtx', CExternType.funcs]

theorem bodyOf_func (fs : List (String × EFnL)) (f : EFnL) (j : Nat) :
    (bodyOf fs f).funcs[j]? = ((efnSigsL fs)[j]?).map sigDef := by
  rw [show (bodyOf fs f).funcs = (ctxOf fs).funcs from rfl, ctx_funcs, dts, List.getElem?_map]

theorem sigs_length (fs : List (String × EFnL)) : (efnSigsL fs).length = fs.length := by
  simp [efnSigsL]

/-! ## Reification of bodies -/

mutual
/-- Reification with statement prefixes in any context with the body's locals and the module's
function table: every well-typed tree reifies to its `pw`. Block and `if` bodies are reified in
`C.withLabel [t]`, which has the same tables. -/
theorem reifies_etreeIn (fs : List (String × EFnL)) (hlen : fs.length < 2 ^ 32)
    (ps : List NumType) (hps : ps.length < 2 ^ 32) (C : Context)
    (hloc : ∀ k : Nat, C.locals[k]? = (ps[k]?).map fun nt => (⟨.set, Ty.num nt⟩ : LocalType))
    (hfun : ∀ j : Nat, C.funcs[j]? = ((efnSigsL fs)[j]?).map sigDef) :
    ∀ (e : ETree) (r : NumType), e.ty? ps (efnSigsL fs) = some r →
      ReifiesP C e.code r e.term e.pw.1 e.pw.2
  | .local k, r, h => by
    simp only [ETree.ty?] at h
    have hk : k < 2 ^ 32 := by
      have := (List.getElem?_eq_some_iff.mp h).1
      omega
    have hl : C.locals[k]? = some ⟨.set, Ty.num r⟩ := by
      rw [hloc, h]; rfl
    have := reifiesP_of_reifies (reifies_local C k hk r hl)
    simp only [ETree.code, ETree.term, ETree.pw, idx_eq k hk]
    exact this
  | .int t b, r, h => by
    simp only [ETree.ty?, Option.some.injEq] at h
    subst h
    exact reifiesP_of_reifies (reifies_int C t b)
  | .flt t b, r, h => by
    simp only [ETree.ty?, Option.some.injEq] at h
    subst h
    exact reifiesP_of_reifies (reifies_float C t b)
  | .fbin t o a b, r, h => by
    simp only [ETree.ty?] at h
    split at h
    · rename_i hab
      simp only [Option.some.injEq] at h
      subst h
      exact reifiesP_fbin o (reifies_etreeIn fs hlen ps hps C hloc hfun a _ hab.1)
        (reifies_etreeIn fs hlen ps hps C hloc hfun b _ hab.2)
    · cases h
  | .fcmp t o a b, r, h => by
    simp only [ETree.ty?] at h
    split at h
    · rename_i hab
      simp only [Option.some.injEq] at h
      subst h
      exact reifiesP_fcmp o (reifies_etreeIn fs hlen ps hps C hloc hfun a _ hab.1)
        (reifies_etreeIn fs hlen ps hps C hloc hfun b _ hab.2)
    · cases h
  | .icmp t o a b, r, h => by
    simp only [ETree.ty?] at h
    split at h
    · rename_i hab
      simp only [Option.some.injEq] at h
      subst h
      exact reifiesP_icmp o (reifies_etreeIn fs hlen ps hps C hloc hfun a _ hab.1)
        (reifies_etreeIn fs hlen ps hps C hloc hfun b _ hab.2)
    · cases h
  | .bin t o a b, r, h => by
    simp only [ETree.ty?] at h
    split at h
    · rename_i hab
      simp only [Option.some.injEq] at h
      subst h
      exact reifiesP_bin o (reifies_etreeIn fs hlen ps hps C hloc hfun a _ hab.1)
        (reifies_etreeIn fs hlen ps hps C hloc hfun b _ hab.2)
    · cases h
  | .eqz t a, r, h => by
    simp only [ETree.ty?] at h
    split at h
    · rename_i ha
      simp only [Option.some.injEq] at h
      subst h
      exact reifiesP_eqz (reifies_etreeIn fs hlen ps hps C hloc hfun a _ ha)
    · cases h
  | .sel a b c, r, h => by
    simp only [ETree.ty?] at h
    split at h
    · rename_i nt ha
      split at h
      · rename_i hbc
        simp only [Option.some.injEq] at h
        subst h
        exact reifiesP_select (reifies_etreeIn fs hlen ps hps C hloc hfun a _ ha)
          (reifies_etreeIn fs hlen ps hps C hloc hfun b _ hbc.1)
          (reifies_etreeIn fs hlen ps hps C hloc hfun c _ hbc.2)
      · cases h
    · cases h
  | .funop t o a, r, h => by
    simp only [ETree.ty?] at h
    split at h
    · rename_i ha
      simp only [Option.some.injEq] at h
      subst h
      exact reifiesP_funop o (reifies_etreeIn fs hlen ps hps C hloc hfun a _ ha)
    · cases h
  | .hoist t o a, r, h => by
    simp only [ETree.ty?] at h
    split at h
    · rename_i ha
      simp only [Option.some.injEq] at h
      subst h
      exact reifiesP_funop o (reifies_etreeIn fs hlen ps hps C hloc hfun a _ ha)
    · cases h
  | .call j args, r, h => by
    simp only [ETree.ty?] at h
    split at h
    · rename_i s' hj
      split at h
      · rename_i hargs
        simp only [Option.some.injEq] at h
        subst h
        have hjl : j < 2 ^ 32 := by
          have := (List.getElem?_eq_some_iff.mp hj).1
          rw [sigs_length] at this
          omega
        obtain ⟨as, hcode, hterm, hcs, hnt⟩ :=
          reifies_etreesIn fs hlen ps hps C hloc hfun args s'.1 hargs
        have hf : C.funcs[(⟨Convert.idx j⟩ : Idx .func).toNat]? = some (sigDef s') := by
          rw [show (⟨Convert.idx j⟩ : Idx .func).toNat = j from Nat.mod_eq_of_lt hjl, hfun, hj]
          rfl
        have hpl : (nums s'.1).toList = as.map fun a => Ty.num a.nt := by
          rw [toList_nums, ← hnt, List.map_map]; rfl
        have hrl : (nums [s'.2]).toList = [Ty.num s'.2] := by rw [toList_nums]; rfl
        have hc := reifiesP_call C ⟨Convert.idx j⟩ (sigDef s') _ _ s'.2 hf
          (funcOfDef_sig s') as hpl hrl
        rw [hcode, hterm, hcs,
          show (⟨Convert.idx j⟩ : Idx .func).toNat = j from Nat.mod_eq_of_lt hjl] at hc
        exact hc
      · cases h
    · cases h
  | .block t e, r, h => by
    simp only [ETree.ty?] at h
    split at h
    · rename_i he
      simp only [Option.some.injEq] at h
      subst h
      exact reifiesP_block (reifies_etreeIn fs hlen ps hps (C.withLabel [Ty.num t]) hloc hfun e _ he)
    · cases h
  | .ite t c a b, r, h => by
    simp only [ETree.ty?] at h
    split at h
    · rename_i hcab
      simp only [Option.some.injEq] at h
      subst h
      exact reifiesP_if (reifies_etreeIn fs hlen ps hps C hloc hfun c _ hcab.1)
        (reifies_etreeIn fs hlen ps hps (C.withLabel [Ty.num t]) hloc hfun a _ hcab.2.1)
        (reifies_etreeIn fs hlen ps hps (C.withLabel [Ty.num t]) hloc hfun b _ hcab.2.2)
    · cases h

theorem reifies_etreesIn (fs : List (String × EFnL)) (hlen : fs.length < 2 ^ 32)
    (ps : List NumType) (hps : ps.length < 2 ^ 32) (C : Context)
    (hloc : ∀ k : Nat, C.locals[k]? = (ps[k]?).map fun nt => (⟨.set, Ty.num nt⟩ : LocalType))
    (hfun : ∀ j : Nat, C.funcs[j]? = ((efnSigsL fs)[j]?).map sigDef) :
    ∀ (args : List ETree) (ts : List NumType), ETree.tys? ps (efnSigsL fs) args = some ts →
      ∃ as : List (ReifiedP C), as.flatMap (·.code) = ETree.codes args ∧
        as.map (·.term) = ETree.terms args ∧ ReifiedP.convs as = ETree.cs args ∧
        as.map (·.nt) = ts
  | [], ts, h => by
    simp only [ETree.tys?, Option.some.injEq] at h
    subst h
    exact ⟨[], rfl, rfl, rfl, rfl⟩
  | a :: rest, ts, h => by
    simp only [ETree.tys?] at h
    split at h
    · rename_i t ts' ha hr
      simp only [Option.some.injEq] at h
      subst h
      obtain ⟨as, h1, h2, h3, h4⟩ := reifies_etreesIn fs hlen ps hps C hloc hfun rest ts' hr
      refine ⟨⟨a.code, t, a.term, a.pw.1, a.pw.2,
        reifies_etreeIn fs hlen ps hps C hloc hfun a t ha⟩ :: as, ?_, ?_, ?_, ?_⟩
      · simp [ETree.codes, h1]
      · simp [ETree.terms, h2]
      · simp only [ReifiedP.convs, List.map_cons, ETree.cs] at h3 ⊢
        rw [h3]
      · simp [h4]
    · cases h
end

theorem reifies_etree (fs : List (String × EFnL)) (hlen : fs.length < 2 ^ 32) (f : EFnL)
    (hps : (f.sig.1 ++ f.locals).length < 2 ^ 32) (e : ETree) (r : NumType)
    (h : e.ty? (f.sig.1 ++ f.locals) (efnSigsL fs) = some r) :
    ReifiesP (bodyOf fs f) e.code r e.term e.pw.1 e.pw.2 :=
  reifies_etreeIn fs hlen _ hps (bodyOf fs f) (bodyOf_local fs f) (bodyOf_func fs f) e r h

/-! ## The type section and function table -/

theorem mem_zipIdx {α : Type} {l : List α} {p : α} {i : Nat} (h : (p, i) ∈ l.zipIdx) :
    i < l.length ∧ l[i]? = some p := by
  rw [List.mem_zipIdx_iff_getElem?] at h
  exact ⟨(List.getElem?_eq_some_iff.mp h).1, h⟩

theorem sig_at (fs : List (String × EFnL)) {p : String × EFnL} {i : Nat} (h : (p, i) ∈ fs.zipIdx) :
    (efnSigsL fs)[i]? = some p.2.sig := by
  rw [efnSigsL, List.getElem?_map, (mem_zipIdx h).2]; rfl

theorem types_etrees (fs : List (String × EFnL)) : (etreesModL fs).types = (efnSigsL fs).map sigRec := by
  simp [etreesModL, efnSigsL]

theorem types_eq (fs : List (String × EFnL)) :
    defaultCheckers.types? {} (etreesModL fs).types = some (dts fs) := by
  rw [types_etrees]; exact typesCheck_sigs (efnSigsL fs) {}

theorem type_at (fs : List (String × EFnL)) (hlen : fs.length < 2 ^ 32) {p : String × EFnL} {i : Nat}
    (h : (p, i) ∈ fs.zipIdx) :
    ({ types := dts fs } : Context).type? ⟨Convert.idx i⟩ = some (sigDef p.2.sig) := by
  have hi : i < 2 ^ 32 := by have := (mem_zipIdx h).1; omega
  rw [idx_eq i hi, dts, type_sigs _ i hi, sig_at fs h]; rfl

theorem optMapM {α β : Type} {F : α → Option β} {G : α → β} : ∀ {L : List α},
    (∀ x ∈ L, F x = some (G x)) → L.mapM F = some (L.map G)
  | [], _ => rfl
  | a :: L, h => by
    rw [List.mapM_cons, h a List.mem_cons_self,
      optMapM (F := F) (G := G) fun x hx => h x (List.mem_cons_of_mem a hx)]
    rfl

/-- Function `i` of the module. -/
def efnFunc (x : (String × EFnL) × Nat) : Func :=
  Func.mk ⟨Convert.idx x.2⟩ (x.1.2.locals.map ValType.num) x.1.2.body.code

theorem funcs_etrees (fs : List (String × EFnL)) : (etreesModL fs).funcs = fs.zipIdx.map efnFunc :=
  rfl

theorem zipIdx_sigs (fs : List (String × EFnL)) :
    fs.zipIdx.map (fun x => sigDef x.1.2.sig) = dts fs := by
  rw [show (fun x : (String × EFnL) × Nat => sigDef x.1.2.sig) = (fun p => sigDef p.2.sig) ∘ Prod.fst
    from rfl, ← List.map_map, List.zipIdx_map_fst, dts, efnSigsL, List.map_map]; rfl

theorem fdts_eq (fs : List (String × EFnL)) (hlen : fs.length < 2 ^ 32) :
    (etreesModL fs).funcs.mapM (fun f => ({ types := dts fs } : Context).type? f.type) =
      some (dts fs) := by
  rw [funcs_etrees, List.mapM_map]
  conv_rhs => rw [← zipIdx_sigs]
  apply optMapM
  intro x hx
  obtain ⟨p, i⟩ := x
  exact type_at fs hlen hx


/-! ## What the module proof needs of a body -/

/-- The length bound of a function's parameters and declared locals. -/
theorem hps_of {fs : List (String × EFnL)} (hb : localsBoundedL fs) (p : String × EFnL)
    (hp : p ∈ fs) : (p.2.sig.1 ++ p.2.locals).length < 2 ^ 32 := by
  rw [List.length_append]; exact hb p hp

/-- **Each body**, with its statement prefix: its validation and fold equations in the actual
body context, and its conversion as a function body to exactly `e.stmts = e.pw.1 ++ [e.pw.2]`. -/
theorem body_facts (fs : List (String × EFnL)) (hlen : fs.length < 2 ^ 32) (s : EFnL)
    (hps : (s.sig.1 ++ s.locals).length < 2 ^ 32) (e : ETree) (r : NumType)
    (h : e.bodyTy? (s.sig.1 ++ s.locals) (efnSigsL fs) = some r) :
    (∀ (S : List CValType) (g : Option (List CValType)) (rest : List Instr),
      checkSeq atomC tyOkC (bodyOf fs s) S false g (e.code ++ rest) =
        checkSeq atomC tyOkC (bodyOf fs s) (S ++ [Ty.num r]) false g rest) ∧
    (∀ (S : List CValType) (stk : List Fold.Entry) (rest : List Instr),
      Fold.foldSeq Stack.oracle ⟨bodyOf fs s, S, false⟩ stk (e.code ++ rest) =
        Fold.foldSeq Stack.oracle ⟨bodyOf fs s, S ++ [Ty.num r], false⟩ ((e.term, 1) :: stk) rest) ∧
    (∀ (tys : List Silmaril.Wasm.SubType) (d : Nat),
      Convert.forest tys d [e.term] = .ok (e.stmts, [])) := by
  have hr := reifies_etree fs hlen s hps e r h
  exact ⟨hr.check, hr.fold, fun tys d => forest_reifiedP hr tys d⟩

/-! ## Validation -/

theorem exprC_body {C : Context} {code : List Instr} {r : NumType}
    (hck : ∀ (S : List CValType) (g : Option (List CValType)) (rest : List Instr),
      checkSeq atomC tyOkC C S false g (code ++ rest) =
        checkSeq atomC tyOkC C (S ++ [Ty.num r]) false g rest) :
    exprC C code (nums [r]).toList = true := by
  have hc := hck [] (some (nums [r]).toList) []
  rw [List.append_nil] at hc
  unfold exprC checkExpr?
  rw [hc, toList_nums]
  simp only [List.map_cons, List.map_nil, List.nil_append, checkSeq, endPad, Bool.false_eq_true,
    ↓reduceIte, List.replicate_zero, resOk_num, Bool.and_true, Bool.true_and]
  have hs : resSub C.toTypeCtx [Ty.num r] [Ty.num r] = true := resSub_num _ [r]
  simp [hs]

theorem ctx_types (fs : List (String × EFnL)) : (ctxOf fs).types = dts fs := rfl

theorem funcCheck_efn (fs : List (String × EFnL)) (hlen : fs.length < 2 ^ 32)
    (hb : localsBoundedL fs) (htys : typesOkL fs = true) {p : String × EFnL} {i : Nat}
    (h : (p, i) ∈ fs.zipIdx) :
    funcCheck tyOkC exprC (ctxOf fs) (efnFunc (p, i)) (sigDef p.2.sig) = true := by
  have hm := List.fst_mem_of_mem_zipIdx h
  have hty : p.2.body.bodyTy? (p.2.sig.1 ++ p.2.locals) (efnSigsL fs) = some p.2.sig.2 := by
    have := List.all_eq_true.mp htys p hm
    simpa using this
  have hr := body_facts fs hlen p.2 (hps_of hb p hm) p.2.body p.2.sig.2 hty
  have ht : (ctxOf fs).type? (efnFunc (p, i)).type = some (sigDef p.2.sig) := type_at fs hlen h
  unfold funcCheck
  simp only [ht, ↓reduceIte, expand_sig, show (efnFunc (p, i)).locals = p.2.locals.map ValType.num
    from rfl, localsCheck_nums]
  exact exprC_body hr.1

theorem allPairs_efn (C : Context) : ∀ (l : List ((String × EFnL) × Nat)),
    (∀ x ∈ l, funcCheck tyOkC exprC C (efnFunc x) (sigDef x.1.2.sig) = true) →
      allPairs (funcCheck tyOkC exprC C) (l.map efnFunc) (l.map fun x => sigDef x.1.2.sig) = true
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.map_cons, allPairs, h x List.mem_cons_self, Bool.true_and]
    exact allPairs_efn C xs fun y hy => h y (List.mem_cons_of_mem x hy)

theorem globals_nil (fs : List (String × EFnL)) :
    defaultCheckers.globals? (moduleCtx' (etreesModL fs) (dts fs) [] (dts fs)) [] = some [] := by
  with_unfolding_all rfl

theorem funcs_len (fs : List (String × EFnL)) : (ctxOf fs).funcs.length = fs.length := by
  rw [ctx_funcs, dts, List.length_map, sigs_length]

theorem validate_etrees (fs : List (String × EFnL)) (hlen : fs.length < 2 ^ 32)
    (hnd : (fs.map Prod.fst).Nodup) (hb : localsBoundedL fs) (htys : typesOkL fs = true) :
    (validate? (etreesModL fs)).isSome := by
  have hex : (etreesModL fs).exports = expOf fs := rfl
  obtain ⟨xs, hxs⟩ := Option.isSome_iff_exists.mp (exports_isSome_of fs (ctxOf fs) (funcs_len fs) hlen)
  have hfunc : defaultCheckers.func = funcCheck tyOkC exprC := rfl
  unfold validate? checkModule?
  have himp : (etreesModL fs).imports = [] := rfl
  have htags : (etreesModL fs).tags = [] := rfl
  have hglob : (etreesModL fs).globals = [] := rfl
  have htab : (etreesModL fs).tables = [] := rfl
  have hmem : (etreesModL fs).memories = [] := rfl
  have hdata : (etreesModL fs).data = [] := rfl
  have helems : (etreesModL fs).elems = [] := rfl
  have hstart : (etreesModL fs).start = none := rfl
  have hctx : moduleCtx (etreesModL fs) (moduleCtx' (etreesModL fs) (dts fs) [] (dts fs))
      [] [] [] [] [] = ctxOf fs := rfl
  have hall : allPairs (funcCheck tyOkC exprC (ctxOf fs)) (etreesModL fs).funcs (dts fs) = true := by
    rw [funcs_etrees, ← zipIdx_sigs]
    exact allPairs_efn (ctxOf fs) fs.zipIdx fun x hx => by
      obtain ⟨p, i⟩ := x; exact funcCheck_efn fs hlen hb htys hx
  simp only [types_eq, Option.bind_eq_bind, Option.bind_some, himp, List.mapM_nil,
    Option.pure_def, fdts_eq fs hlen, htags, htab, hmem, hdata, helems, hstart,
    List.map_nil, hfunc, List.all_nil, Option.all_none, allPairs, Bool.and_true, Bool.true_and]
  rw [hglob, globals_nil]
  simp only [Option.bind_some, hctx, hall, ite_true, hex, hxs, names_expOf, hnd]
  rfl

/-! ## Fold -/

theorem funcState_efn (fs : List (String × EFnL)) (hlen : fs.length < 2 ^ 32) {p : String × EFnL}
    {i : Nat} (h : (p, i) ∈ fs.zipIdx) :
    Stack.funcState? (ctxOf fs) (efnFunc (p, i)) = some ⟨bodyOf fs p.2, [], false⟩ := by
  have ht : (ctxOf fs).type? (efnFunc (p, i)).type = some (sigDef p.2.sig) := type_at fs hlen h
  simp only [Stack.funcState?, ht, Option.bind_eq_bind, Option.bind_some, expand_sig,
    show (efnFunc (p, i)).locals = p.2.locals.map ValType.num from rfl, localsCheck_nums]
  rfl

theorem foldFunc_efn (fs : List (String × EFnL)) (hlen : fs.length < 2 ^ 32)
    (hb : localsBoundedL fs) (htys : typesOkL fs = true) {p : String × EFnL} {i : Nat}
    (h : (p, i) ∈ fs.zipIdx) :
    Stack.foldFunc? (ctxOf fs) (efnFunc (p, i)) = some [p.2.body.term] := by
  have hm := List.fst_mem_of_mem_zipIdx h
  have hty : p.2.body.bodyTy? (p.2.sig.1 ++ p.2.locals) (efnSigsL fs) = some p.2.sig.2 := by
    have := List.all_eq_true.mp htys p hm
    simpa using this
  have hf : Fold.foldSeq Stack.oracle ⟨bodyOf fs p.2, [], false⟩ [] p.2.body.code =
      [(p.2.body.term, 1)] := by
    have := (body_facts fs hlen p.2 (hps_of hb p hm) p.2.body p.2.sig.2 hty).2.1 [] [] []
    rw [List.append_nil] at this
    rw [this]; rfl
  simp only [Stack.foldFunc?, funcState_efn fs hlen h, Option.map_some, Fold.fold]
  show (match Fold.foldSeq Stack.oracle ⟨bodyOf fs p.2, [], false⟩ [] (efnFunc (p, i)).body with
    | _ => _) = _
  rw [show (efnFunc (p, i)).body = p.2.body.code from rfl, hf]
  rfl

theorem moduleContext_etrees (fs : List (String × EFnL)) (hlen : fs.length < 2 ^ 32) :
    Stack.moduleContext? (etreesModL fs) = some (ctxOf fs) := by
  have himp : (etreesModL fs).imports = [] := rfl
  have htags : (etreesModL fs).tags = [] := rfl
  have hglob : (etreesModL fs).globals = [] := rfl
  have htab : (etreesModL fs).tables = [] := rfl
  have helems : (etreesModL fs).elems = [] := rfl
  unfold Stack.moduleContext?
  simp only [types_eq, Option.bind_eq_bind, Option.bind_some, himp, List.mapM_nil,
    Option.pure_def, fdts_eq fs hlen, htags, htab, helems, List.map_nil]
  rw [hglob, globals_nil]
  rfl

theorem foldModule_etrees (fs : List (String × EFnL)) (hlen : fs.length < 2 ^ 32)
    (hb : localsBoundedL fs) (htys : typesOkL fs = true) :
    Stack.foldModule? (etreesModL fs) = some (fs.map fun p => [p.2.body.term]) := by
  unfold Stack.foldModule?
  rw [moduleContext_etrees fs hlen]
  simp only [Option.bind_eq_bind, Option.bind_some, funcs_etrees]
  rw [show (fs.map fun p => [p.2.body.term]) = fs.zipIdx.map (fun x => [x.1.2.body.term]) by
    rw [show (fun x : (String × EFnL) × Nat => [x.1.2.body.term]) = (fun p => [p.2.body.term]) ∘ Prod.fst
      from rfl, ← List.map_map, List.zipIdx_map_fst], List.mapM_map]
  apply optMapM
  intro x hx
  obtain ⟨p, i⟩ := x
  exact foldFunc_efn fs hlen hb htys hx

/-! ## Signatures and fields -/

theorem mapM_valType : ∀ l : List NumType,
    (l.map ValType.num).mapM Convert.valType = .ok (l.map Convert.numType)
  | [] => rfl
  | a :: l => by
    simp only [List.map_cons, List.mapM_cons, mapM_valType l]
    rfl

theorem funcType_unnamed (s : NumSig) :
    Convert.funcType ⟨s.1.map ValType.num, [ValType.num s.2]⟩ none =
      .ok ⟨s.1.map fun nt => Convert.L (none, Convert.numType nt), [Convert.numType s.2]⟩ := by
  simp only [Convert.funcType, mapM_valType, bind, Except.bind, pure, Except.pure, List.map_map]
  rfl

theorem getD_localName (n i : Nat) :
    ((List.range n).map Convert.localName).getD i (Convert.localName i) = Convert.localName i := by
  by_cases h : i < n
  · simp [List.getD_eq_getElem?_getD, h]
  · simp [List.getD_eq_getElem?_getD, h]

theorem funcType_named (s : NumSig) :
    Convert.funcType ⟨s.1.map ValType.num, [ValType.num s.2]⟩
        (some ((List.range s.1.length).map Convert.localName)) = .ok (sigFuncType s) := by
  simp only [Convert.funcType, mapM_valType, bind, Except.bind, pure, Except.pure, getD_localName]
  rfl

theorem typeDefinitions_etrees (fs : List (String × EFnL)) :
    (etreesModL fs).typeDefinitions = (efnSigsL fs).map sigSub := by
  simp only [Module.typeDefinitions, etreesModL, efnSigsL]
  induction fs with
  | nil => rfl
  | cons p ps ih => simp [List.flatMap_cons, sigRec] at ih ⊢; exact ih

theorem funcTypeOf_at (fs : List (String × EFnL)) (hlen : fs.length < 2 ^ 32) {p : String × EFnL}
    {i : Nat} (h : (p, i) ∈ fs.zipIdx) :
    Convert.funcTypeOf (etreesModL fs) ⟨Convert.idx i⟩ =
      .ok ⟨p.2.sig.1.map ValType.num, [ValType.num p.2.sig.2]⟩ := by
  have hi : i < 2 ^ 32 := by have := (mem_zipIdx h).1; omega
  unfold Convert.funcTypeOf
  rw [typeDefinitions_etrees, show (⟨Convert.idx i⟩ : Idx .type_).toNat = i from
    Nat.mod_eq_of_lt hi, List.getElem?_map, sig_at fs h]
  rfl

theorem typeField_sig (i : Nat) (s : NumSig) :
    Convert.typeField i (sigRec s) = .ok (sigTypeField i s) := by
  simp only [sigRec, sigSub, Convert.typeField, funcType_unnamed, bind, Except.bind, pure,
    Except.pure]
  rfl

/-- The declaration production writes for a declared local `(t, j)` after `np` parameters (for a
numeric `t`). -/
def declOf (np : Nat) (x : ValType × Nat) : Wax.Full.Instr Wax.Full.Loc :=
  match x.1 with
  | .num t => Convert.mk (.let_ [(some (Convert.ident (Convert.localName (np + x.2))),
      some (Convert.numType t))] none)
  | _ => Convert.hole

/-- The declarations of the declared numeric locals are `declsOf`. -/
theorem declsOf_eq (np : Nat) (ls : List NumType) :
    ((ls.map ValType.num).zipIdx).map (declOf np) = declsOf np ls := by
  rw [List.zipIdx_map, List.map_map]
  rfl

theorem funcField_etrees (fs : List (String × EFnL)) (hlen : fs.length < 2 ^ 32)
    (hb : localsBoundedL fs) (htys : typesOkL fs = true) {p : String × EFnL} {i : Nat}
    (h : (p, i) ∈ fs.zipIdx) :
    Convert.funcField (etreesModL fs) i (efnFunc (p, i)) [p.2.body.term] =
      .ok (etreeFnFieldL i p.2 p.1) := by
  have hm := List.fst_mem_of_mem_zipIdx h
  have hi : i < 2 ^ 32 := by have := (mem_zipIdx h).1; omega
  have hty : p.2.body.bodyTy? (p.2.sig.1 ++ p.2.locals) (efnSigsL fs) = some p.2.sig.2 := by
    have := List.all_eq_true.mp htys p hm
    simpa using this
  have hfor := (body_facts fs hlen p.2 (hps_of hb p hm) p.2.body p.2.sig.2 hty).2.2
    (etreesModL fs).typeDefinitions 1
  have hexp := exportAttrs_of fs (etreesModL fs) rfl hlen p i h
  have hstart : Convert.startAttrs (etreesModL fs) i = [] := rfl
  have hft := funcTypeOf_at fs hlen h
  have hnt := funcType_named p.2.sig
  unfold Convert.funcField
  simp only [show (efnFunc (p, i)).type = ⟨Convert.idx i⟩ from rfl, hft, bind, Except.bind,
    List.length_map, hnt, pure, Except.pure, hfor, hexp, hstart, List.append_nil,
    List.contains_nil]
  rw [mapM_ok (G := declOf p.2.sig.1.length)]
  · rw [show (efnFunc (p, i)).locals = p.2.locals.map ValType.num from rfl, declsOf_eq]
    rw [show (⟨Convert.idx i⟩ : Idx .type_).toNat = i from Nat.mod_eq_of_lt hi]
    rfl
  · intro x hx
    rw [show (efnFunc (p, i)).locals = p.2.locals.map ValType.num from rfl, List.zipIdx_map,
      List.mem_map] at hx
    obtain ⟨⟨t, j⟩, _, rfl⟩ := hx
    rfl

theorem funcs_fields (fs : List (String × EFnL)) (hlen : fs.length < 2 ^ 32)
    (hb : localsBoundedL fs) (htys : typesOkL fs = true) :
    (((etreesModL fs).funcs.zip (fs.map fun p => [p.2.body.term])).zipIdx.mapM
      fun (x : (Func × List Fold.Term) × Nat) => Convert.funcField (etreesModL fs) (0 + x.2) x.1.1 x.1.2) =
      .ok (fs.zipIdx.map fun (p, i) => etreeFnFieldL i p.2 p.1) := by
  have hz : ((etreesModL fs).funcs.zip (fs.map fun p => [p.2.body.term])).zipIdx =
      fs.zipIdx.map fun x => ((efnFunc x, [x.1.2.body.term]), x.2) := by
    rw [funcs_etrees]
    apply List.ext_getElem
    · simp
    · intro n h1 h2
      simp [efnFunc]
  rw [hz, List.mapM_map]
  apply mapM_ok
  intro x hx
  obtain ⟨p, i⟩ := x
  simp only [Function.comp, Nat.zero_add]
  exact funcField_etrees fs hlen hb htys hx

theorem types_fields (fs : List (String × EFnL)) :
    (etreesModL fs).types.zipIdx.mapM (fun (r, i) => Convert.typeField i r) =
      .ok (fs.zipIdx.map fun (p, i) => sigTypeField i p.2.sig) := by
  have hz : (etreesModL fs).types.zipIdx = fs.zipIdx.map fun x => (sigRec x.1.2.sig, x.2) := by
    apply List.ext_getElem
    · simp [etreesModL]
    · intro n h1 h2
      simp [etreesModL]
  rw [hz, List.mapM_map]
  apply mapM_ok
  intro x _
  obtain ⟨p, i⟩ := x
  exact typeField_sig i p.2.sig

theorem decompile_etrees (fs : List (String × EFnL)) (hlen : fs.length < 2 ^ 32)
    (hnd : (fs.map Prod.fst).Nodup) (hb : localsBoundedL fs) (htys : typesOkL fs = true) :
    Convert.decompile (etreesModL fs) = .ok (etreesAstL fs) := by
  obtain ⟨v, hv⟩ := Input.ofModule_ok_iff.mpr
    (validate?_isSome_iff.mp (validate_etrees fs hlen hnd hb htys))
  have hnfi : (etreesModL fs).importedFunctions = [] := rfl
  have himp : (etreesModL fs).imports = [] := rfl
  have hglob : (etreesModL fs).globals = [] := rfl
  have hstart : (etreesModL fs).start = none := rfl
  have hfl : (etreesModL fs).funcs.length = fs.length := by simp [etreesModL]
  have hlow := loweredExports_of fs (etreesModL fs) himp hglob hfl rfl hlen
  have hmem : (etreesModL fs).memories = [] := rfl
  have hempty : ((etreesModL fs).tables.isEmpty &&
      (etreesModL fs).data.isEmpty && (etreesModL fs).elems.isEmpty &&
      (etreesModL fs).tags.isEmpty) = true := rfl
  unfold Convert.decompile
  simp only [hv, foldModule_etrees fs hlen hb htys, hnfi, himp, hglob, hstart, List.length_nil,
    List.filter_nil, hlow, beq_self_eq_true, types_fields, hempty,
    hmem, List.zipIdx_nil, List.map_nil, List.append_nil]
  simp only [bind, Except.bind, pure, Except.pure, List.foldlM_nil, List.mapM_nil]
  rw [funcs_fields fs hlen hb htys]
  simp only [↓reduceIte, List.append_nil, etreesAstL]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ETreesP
