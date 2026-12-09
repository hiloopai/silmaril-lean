module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.XTrees.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamBodies
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamWrites
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamIntUn
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamCvt

@[expose] public section

/-! # Proofs: production decompile of modules combining direct calls with `local.tee`/`local.set`

* **Direct calls with writes** (`reifiesW_callSig`): a call to function `j` whose table entry is
  `sigDef s`, on write-tracking operands whose types are exactly `s.1`, is `ReifiesW` with
  result `s.2` and its operands' writes in order. This is the existing `reifiesW_call` with
  production's `funcOfDef?` on `sigDef s` (`funcOfDef_sig`). Its hypotheses are the function
  table entry and the operand types. Conversion success is not assumed: each operand's
  `ReifiesW` gives its own conversion.
* **Writes are to existing locals** (`ws_lt`, `wss_lt`); this discharges `localsOk` on block
  and `if` bodies (`localsOk_ws`).
* **Integer unary operators** (`.iun`): `reifiesW_iunop` (`ParamIntUn`) under the Wasm guard
  `o.valid t`, with production's hazard cut.
* **Numeric conversions** (`.cvt`): `reifiesW_cvt` (`ParamCvt`) on an operand of type
  `c.source`, giving type `c.target`, with production's hazard cut.
* **Reification** (`reifies_xtree`, mutual with `reifies_xtrees` for call operands): every
  well-typed tree is `ReifiesW` with writes `XTree.ws` and conversion `XTree.pw`. This holds in
  any context whose locals are `ps` (all `set`) and whose function table is `sigs.map sigDef`.
* **Bodies and module** (`xbody_ok`, `decompile_xtrees`, `validate_xtrees`): write statements
  by `reifiesS_set`, composed by `forest_seq`, give `BodyOk`. The module follows from the shared
  `decompile_bfns` / `validate_bfns`.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.XTreesP

open Silmaril.Wasm Silmaril.Wasm.Validation Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ReifyP
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumSigP
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.WritesP
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.BodiesP (BodyOk bodyOf bodyOf_local
  bodyOf_func decompile_bfns validate_bfns)
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ETreesP (idx_eq localTy_eq)

mutual
/-- **Every local a well-typed tree writes exists.** -/
theorem ws_lt (ps : List NumType) (sigs : List NumSig) : ∀ (e : XTree) (r : NumType),
    e.ty? ps sigs = some r → ∀ k ∈ e.ws, k < ps.length
  | .local _, _, _, _, hk | .int _ _, _, _, _, hk | .flt _ _, _, _, _, hk => by
    simp [XTree.ws] at hk
  | .tee j a, r, h, k, hk => by
    simp only [XTree.ty?] at h
    split at h
    · rename_i t hj
      split at h
      · rename_i ha
        simp only [XTree.ws, List.mem_append, List.mem_singleton] at hk
        rcases hk with hk | rfl
        · exact ws_lt ps sigs a t ha k hk
        · exact (List.getElem?_eq_some_iff.mp hj).1
      · cases h
    · cases h
  | .bin _ _ a b, r, h, k, hk | .fbin _ _ a b, r, h, k, hk | .icmp _ _ a b, r, h, k, hk
  | .fcmp _ _ a b, r, h, k, hk => by
    simp only [XTree.ty?] at h
    split at h
    · rename_i hab
      simp only [XTree.ws, List.mem_append] at hk
      rcases hk with hk | hk
      · exact ws_lt ps sigs a _ hab.1 k hk
      · exact ws_lt ps sigs b _ hab.2 k hk
    · cases h
  | .eqz _ a, r, h, k, hk | .funop _ _ a, r, h, k, hk => by
    simp only [XTree.ty?] at h
    split at h
    · rename_i ha
      exact ws_lt ps sigs a _ ha k hk
    · cases h
  | .sel a b c, r, h, k, hk => by
    simp only [XTree.ty?] at h
    split at h
    · rename_i nt ha
      split at h
      · rename_i hbc
        simp only [XTree.ws, List.mem_append] at hk
        rcases hk with (hk | hk) | hk
        · exact ws_lt ps sigs a _ ha k hk
        · exact ws_lt ps sigs b _ hbc.1 k hk
        · exact ws_lt ps sigs c _ hbc.2 k hk
      · cases h
    · cases h
  | .block _ _, _, _, _, hk => by simp [XTree.ws] at hk
  | .ite _ c _ _, r, h, k, hk => by
    simp only [XTree.ty?] at h
    split at h
    · rename_i hcab
      exact ws_lt ps sigs c _ hcab.1 k hk
    · cases h
  | .call j args, r, h, k, hk => by
    simp only [XTree.ty?] at h
    split at h
    · rename_i s' _
      split at h
      · rename_i hargs
        exact wss_lt ps sigs args s'.1 hargs k hk
      · cases h
    · cases h
  | .iun _ _ a, r, h, k, hk => by
    simp only [XTree.ty?] at h
    split at h
    · rename_i ha
      exact ws_lt ps sigs a _ ha.2 k hk
    · cases h
  | .cvt _ a, r, h, k, hk => by
    simp only [XTree.ty?] at h
    split at h
    · rename_i ha
      exact ws_lt ps sigs a _ ha k hk
    · cases h

theorem wss_lt (ps : List NumType) (sigs : List NumSig) : ∀ (args : List XTree)
    (ts : List NumType), XTree.tys? ps sigs args = some ts → ∀ k ∈ XTree.wss args, k < ps.length
  | [], _, _, _, hk => by simp [XTree.wss] at hk
  | a :: as, ts, h, k, hk => by
    simp only [XTree.tys?] at h
    split at h
    · rename_i t ts' ha has
      simp only [XTree.wss, List.mem_append] at hk
      rcases hk with hk | hk
      · exact ws_lt ps sigs a t ha k hk
      · exact wss_lt ps sigs as ts' has k hk
    · cases h
end

/-- Production's `localsOk` on the writes of a well-typed tree. -/
theorem localsOk_ws (ps : List NumType) (sigs : List NumSig) (C : Context)
    (hloc : ∀ k : Nat, C.locals[k]? = (ps[k]?).map fun nt => (⟨.set, Ty.num nt⟩ : LocalType))
    (e : XTree) (r : NumType) (h : e.ty? ps sigs = some r) : localsOk C e.ws = true := by
  unfold localsOk
  rw [List.all_eq_true]
  intro k hk
  rw [hloc, List.getElem?_eq_getElem (ws_lt ps sigs e r h k hk)]
  rfl

/-- **A direct call on write-tracking operands, at a numeric signature.** If function `f`'s
table entry is `sigDef s` and the operands' types are exactly `s.1`, the call is `ReifiesW` with
result `s.2`, its operands' writes in order, and production's general cut over the operands. -/
theorem reifiesW_callSig (C : Context) (f : FuncIdx) (s : NumSig)
    (hf : C.funcs[f.toNat]? = some (sigDef s)) (as : List (ReifiedW C))
    (hnt : as.map (·.nt) = s.1) :
    ReifiesW C (as.flatMap (·.code) ++ [.call f]) s.2 (as.flatMap (·.ws))
      (.node (Fold.head (.call f)) 0 (as.map (·.term)) [])
      (cutPre false (ReifiedW.convs as))
      (Convert.mk (.call (Convert.mk (.get (Convert.ident (Convert.funcName f.toNat))))
        (cutOps false (ReifiedW.convs as)))) := by
  have hpl : (nums s.1).toList = as.map fun a => Ty.num a.nt := by
    rw [toList_nums, ← hnt, List.map_map]; rfl
  have hrl : (nums [s.2]).toList = [Ty.num s.2] := by rw [toList_nums]; rfl
  exact reifiesW_call C f (sigDef s) _ _ s.2 hf (funcOfDef_sig s) as hpl hrl

mutual
/-- **Every well-typed tree is reified with its writes**, in any context whose locals are `ps`,
all `set`. -/
theorem reifies_xtree (ps : List NumType) (hps : ps.length < 2 ^ 32) (sigs : List NumSig)
    (hsigs : sigs.length < 2 ^ 32) : ∀ (C : Context),
    (∀ k : Nat, C.locals[k]? = (ps[k]?).map fun nt => (⟨.set, Ty.num nt⟩ : LocalType)) →
    (∀ j : Nat, C.funcs[j]? = (sigs[j]?).map sigDef) →
    ∀ (e : XTree) (r : NumType), e.ty? ps sigs = some r →
      ReifiesW C e.code r e.ws e.term e.pw.1 e.pw.2
  | C, hloc, hfun, .local k, r, h => by
    simp only [XTree.ty?] at h
    have hk : k < 2 ^ 32 := by have := (List.getElem?_eq_some_iff.mp h).1; omega
    have hl : C.locals[k]? = some ⟨.set, Ty.num r⟩ := by rw [hloc, h]; rfl
    have := reifiesW_of_reifiesP (reifiesP_of_reifies (reifies_local C k hk r hl))
    simp only [XTree.code, XTree.term, XTree.pw, XTree.ws, idx_eq k hk]
    exact this
  | C, _, _, .int t b, r, h => by
    simp only [XTree.ty?, Option.some.injEq] at h
    subst h
    exact reifiesW_of_reifiesP (reifiesP_of_reifies (reifies_int C t b))
  | C, _, _, .flt t b, r, h => by
    simp only [XTree.ty?, Option.some.injEq] at h
    subst h
    exact reifiesW_of_reifiesP (reifiesP_of_reifies (reifies_float C t b))
  | C, hloc, hfun, .tee k a, r, h => by
    simp only [XTree.ty?] at h
    split at h
    · rename_i t hk'
      split at h
      · rename_i ha
        simp only [Option.some.injEq] at h
        subst h
        have hk : k < 2 ^ 32 := by have := (List.getElem?_eq_some_iff.mp hk').1; omega
        have hl : C.locals[(⟨⟨k, hk⟩⟩ : LocalIdx).toNat]? = some ⟨.set, Ty.num t⟩ := by
          show C.locals[k]? = _
          rw [hloc, hk']; rfl
        have := reifiesW_tee ⟨⟨k, hk⟩⟩ hl (reifies_xtree ps hps sigs hsigs C hloc hfun a t ha)
        simp only [XTree.code, XTree.term, XTree.pw, XTree.ws, idx_eq k hk]
        exact this
      · cases h
    · cases h
  | C, hloc, hfun, .bin t o a b, r, h => by
    simp only [XTree.ty?] at h
    split at h
    · rename_i hab
      simp only [Option.some.injEq] at h
      subst h
      exact reifiesW_bin o (reifies_xtree ps hps sigs hsigs C hloc hfun a _ hab.1)
        (reifies_xtree ps hps sigs hsigs C hloc hfun b _ hab.2)
    · cases h
  | C, hloc, hfun, .fbin t o a b, r, h => by
    simp only [XTree.ty?] at h
    split at h
    · rename_i hab
      simp only [Option.some.injEq] at h
      subst h
      exact reifiesW_fbin o (reifies_xtree ps hps sigs hsigs C hloc hfun a _ hab.1)
        (reifies_xtree ps hps sigs hsigs C hloc hfun b _ hab.2)
    · cases h
  | C, hloc, hfun, .icmp t o a b, r, h => by
    simp only [XTree.ty?] at h
    split at h
    · rename_i hab
      simp only [Option.some.injEq] at h
      subst h
      exact reifiesW_icmp o (reifies_xtree ps hps sigs hsigs C hloc hfun a _ hab.1)
        (reifies_xtree ps hps sigs hsigs C hloc hfun b _ hab.2)
    · cases h
  | C, hloc, hfun, .fcmp t o a b, r, h => by
    simp only [XTree.ty?] at h
    split at h
    · rename_i hab
      simp only [Option.some.injEq] at h
      subst h
      exact reifiesW_fcmp o (reifies_xtree ps hps sigs hsigs C hloc hfun a _ hab.1)
        (reifies_xtree ps hps sigs hsigs C hloc hfun b _ hab.2)
    · cases h
  | C, hloc, hfun, .eqz t a, r, h => by
    simp only [XTree.ty?] at h
    split at h
    · rename_i ha
      simp only [Option.some.injEq] at h
      subst h
      exact reifiesW_eqz (reifies_xtree ps hps sigs hsigs C hloc hfun a _ ha)
    · cases h
  | C, hloc, hfun, .funop t o a, r, h => by
    simp only [XTree.ty?] at h
    split at h
    · rename_i ha
      simp only [Option.some.injEq] at h
      subst h
      exact reifiesW_funop o (reifies_xtree ps hps sigs hsigs C hloc hfun a _ ha)
    · cases h
  | C, hloc, hfun, .sel a b c, r, h => by
    simp only [XTree.ty?] at h
    split at h
    · rename_i nt ha
      split at h
      · rename_i hbc
        simp only [Option.some.injEq] at h
        subst h
        exact reifiesW_select (reifies_xtree ps hps sigs hsigs C hloc hfun a _ ha)
          (reifies_xtree ps hps sigs hsigs C hloc hfun b _ hbc.1) (reifies_xtree ps hps sigs hsigs C hloc hfun c _ hbc.2)
      · cases h
    · cases h
  | C, hloc, hfun, .block t e, r, h => by
    simp only [XTree.ty?] at h
    split at h
    · rename_i he
      simp only [Option.some.injEq] at h
      subst h
      exact reifiesW_block (reifies_xtree ps hps sigs hsigs (C.withLabel [Ty.num t]) hloc hfun e _ he)
        (localsOk_ws ps sigs C hloc e _ he)
    · cases h
  | C, hloc, hfun, .ite t c a b, r, h => by
    simp only [XTree.ty?] at h
    split at h
    · rename_i hcab
      simp only [Option.some.injEq] at h
      subst h
      exact reifiesW_if (reifies_xtree ps hps sigs hsigs C hloc hfun c _ hcab.1)
        (reifies_xtree ps hps sigs hsigs (C.withLabel [Ty.num t]) hloc hfun a _ hcab.2.1)
        (reifies_xtree ps hps sigs hsigs (C.withLabel [Ty.num t]) hloc hfun b _ hcab.2.2)
        (localsOk_ws ps sigs C hloc a _ hcab.2.1) (localsOk_ws ps sigs C hloc b _ hcab.2.2)
    · cases h
  | C, hloc, hfun, .call j args, r, h => by
    simp only [XTree.ty?] at h
    split at h
    · rename_i s' hj
      split at h
      · rename_i hargs
        simp only [Option.some.injEq] at h
        subst h
        have hjl : j < 2 ^ 32 := by have := (List.getElem?_eq_some_iff.mp hj).1; omega
        obtain ⟨as, hcode, hterm, hcs, hnt, hws⟩ :=
          reifies_xtrees ps hps sigs hsigs C hloc hfun args s'.1 hargs
        have hf : C.funcs[(⟨Convert.idx j⟩ : Idx .func).toNat]? = some (sigDef s') := by
          rw [show (⟨Convert.idx j⟩ : Idx .func).toNat = j from Nat.mod_eq_of_lt hjl, hfun, hj]
          rfl
        have hc := reifiesW_callSig C ⟨Convert.idx j⟩ s' hf as hnt
        rw [hcode, hterm, hcs, hws,
          show (⟨Convert.idx j⟩ : Idx .func).toNat = j from Nat.mod_eq_of_lt hjl] at hc
        exact hc
      · cases h
    · cases h
  | C, hloc, hfun, .iun t o a, r, h => by
    simp only [XTree.ty?] at h
    split at h
    · rename_i ha
      simp only [Option.some.injEq] at h
      subst h
      exact Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.IntUnP.reifiesW_iunop o ha.1
        (reifies_xtree ps hps sigs hsigs C hloc hfun a _ ha.2)
    · cases h
  | C, hloc, hfun, .cvt c a, r, h => by
    simp only [XTree.ty?] at h
    split at h
    · rename_i ha
      simp only [Option.some.injEq] at h
      subst h
      exact Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.CvtP.reifiesW_cvt c
        (reifies_xtree ps hps sigs hsigs C hloc hfun a _ ha)
    · cases h

theorem reifies_xtrees (ps : List NumType) (hps : ps.length < 2 ^ 32) (sigs : List NumSig)
    (hsigs : sigs.length < 2 ^ 32) (C : Context)
    (hloc : ∀ k : Nat, C.locals[k]? = (ps[k]?).map fun nt => (⟨.set, Ty.num nt⟩ : LocalType))
    (hfun : ∀ j : Nat, C.funcs[j]? = (sigs[j]?).map sigDef) :
    ∀ (args : List XTree) (ts : List NumType), XTree.tys? ps sigs args = some ts →
      ∃ as : List (ReifiedW C), as.flatMap (·.code) = XTree.codes args ∧
        as.map (·.term) = XTree.terms args ∧ ReifiedW.convs as = XTree.cs args ∧
        as.map (·.nt) = ts ∧ as.flatMap (·.ws) = XTree.wss args
  | [], ts, h => by
    simp only [XTree.tys?, Option.some.injEq] at h
    subst h
    exact ⟨[], rfl, rfl, rfl, rfl, rfl⟩
  | a :: rest, ts, h => by
    simp only [XTree.tys?] at h
    split at h
    · rename_i t ts' ha hr
      simp only [Option.some.injEq] at h
      subst h
      obtain ⟨as, h1, h2, h3, h4, h5⟩ :=
        reifies_xtrees ps hps sigs hsigs C hloc hfun rest ts' hr
      refine ⟨⟨a.code, t, a.ws, a.term, a.pw.1, a.pw.2,
        reifies_xtree ps hps sigs hsigs C hloc hfun a t ha⟩ :: as, ?_, ?_, ?_, ?_, ?_⟩
      · simp [XTree.codes, h1]
      · simp [XTree.terms, h2]
      · simp only [ReifiedW.convs, List.map_cons, XTree.cs] at h3 ⊢
        rw [h3]
      · simp [h4]
      · simp [XTree.wss, h5]
    · cases h
end

/-! ## Bodies and the module -/

/-- **A well-typed write statement is a statement**: the tree's prefix, then `x_k = w`, writing
the tree's locals and then `k`. -/
theorem reifies_xset (f : XFnL) (hps : (f.sig.1 ++ f.locals).length < 2 ^ 32)
    (sigs : List NumSig) (hsigs : sigs.length < 2 ^ 32) (C : Context)
    (hloc : ∀ k : Nat,
      C.locals[k]? = ((f.sig.1 ++ f.locals)[k]?).map fun nt => (⟨.set, Ty.num nt⟩ : LocalType))
    (hfun : ∀ j : Nat, C.funcs[j]? = (sigs[j]?).map sigDef)
    (w : Nat × XTree) (hw : xsetOk f.sig.1 f.locals sigs w = true) :
    ReifiesS C (xsetCode w) (w.2.ws ++ [w.1]) (xsetTerm w) w.2.pw.1 (setWax w.1 w.2.pw.2) := by
  obtain ⟨k, e⟩ := w
  unfold xsetOk at hw
  split at hw
  · rename_i t ht
    have he : e.ty? (f.sig.1 ++ f.locals) sigs = some t := by simpa using hw
    rw [localTy_eq] at ht
    have hk : k < 2 ^ 32 := by have := (List.getElem?_eq_some_iff.mp ht).1; omega
    have hl : C.locals[(⟨⟨k, hk⟩⟩ : LocalIdx).toNat]? = some ⟨.set, Ty.num t⟩ := by
      show C.locals[k]? = _
      rw [hloc, ht]; rfl
    have := reifiesS_set ⟨⟨k, hk⟩⟩ hl (reifies_xtree _ hps sigs hsigs C hloc hfun e t he)
    simp only [xsetCode, xsetTerm, idx_eq k hk]
    exact this
  · cases hw

/-- The write statements of a function, as reified statements in order. -/
theorem reifies_xsets (f : XFnL) (hps : (f.sig.1 ++ f.locals).length < 2 ^ 32)
    (sigs : List NumSig) (hsigs : sigs.length < 2 ^ 32) (C : Context)
    (hloc : ∀ k : Nat,
      C.locals[k]? = ((f.sig.1 ++ f.locals)[k]?).map fun nt => (⟨.set, Ty.num nt⟩ : LocalType))
    (hfun : ∀ j : Nat, C.funcs[j]? = (sigs[j]?).map sigDef) :
    ∀ ws : List (Nat × XTree), (∀ w ∈ ws, xsetOk f.sig.1 f.locals sigs w = true) →
      ∃ ss : List (ReifiedS C), ss.flatMap (·.code) = ws.flatMap xsetCode ∧
        ss.map (·.term) = ws.map xsetTerm ∧
        ss.flatMap (fun s => s.pre ++ [s.wax]) = ws.flatMap xsetStmts
  | [], _ => ⟨[], rfl, rfl, rfl⟩
  | w :: ws, h => by
    obtain ⟨ss, h1, h3, h4⟩ := reifies_xsets f hps sigs hsigs C hloc hfun ws fun x hx =>
      h x (List.mem_cons_of_mem w hx)
    refine ⟨⟨_, _, _, _, _, reifies_xset f hps sigs hsigs C hloc hfun w (h w List.mem_cons_self)⟩ :: ss,
      ?_, ?_, ?_⟩
    · simp [h1]
    · simp [h3]
    · simp only [List.flatMap_cons, h4]; rfl

/-- The functions as `BFn`s. -/
def toBs (fs : List (String × XFnL)) : List (String × BFn) := fs.map fun p => (p.1, p.2.toB)

/-- **Each body is `BodyOk`**: production validation succeeds, the fold gives one arity-0 entry
per write statement then the value, and the forest converts to the statements. -/
theorem xbody_ok (fs : List (String × XFnL)) (hlen : fs.length < 2 ^ 32) (hb : xlocalsBoundedL fs)
    (htys : xtypesOkL fs = true) (p : String × XFnL) (hm : p ∈ fs) :
    BodyOk (toBs fs) p.2.toB := by
  have hps : (p.2.sig.1 ++ p.2.locals).length < 2 ^ 32 := by
    rw [List.length_append]; exact hb p hm
  have hall := List.all_eq_true.mp htys p hm
  simp only [Bool.and_eq_true, beq_iff_eq] at hall
  obtain ⟨hsets, hty⟩ := hall
  let C := bodyOf (toBs fs) p.2.toB
  have hloc := bodyOf_local (toBs fs) p.2.toB
  have hsigs : (xfnSigsL fs).length < 2 ^ 32 := by simpa [xfnSigsL] using hlen
  have hfun : ∀ j : Nat, C.funcs[j]? = ((xfnSigsL fs)[j]?).map sigDef := by
    intro j
    rw [bodyOf_func]
    congr 2
    simp [bfnSigs, xfnSigsL, toBs, XFnL.toB]
  have hr := reifies_xtree _ hps _ hsigs C hloc hfun p.2.body p.2.sig.2 hty
  obtain ⟨ss, h1, h3, h4⟩ := reifies_xsets p.2 hps _ hsigs C hloc hfun p.2.sets
    (fun w hw => List.all_eq_true.mp hsets w hw)
  obtain ⟨hc, hf, hfo, hcv⟩ := forest_seq ss hr
  refine ⟨?_, ?_, fun tys d => ?_⟩
  · have := hc [] (some (nums [p.2.sig.2]).toList) []
    rw [h1, List.append_nil] at this
    show (checkSeq atomC tyOkC C [] false (some (nums [p.2.sig.2]).toList)
      (p.2.sets.flatMap xsetCode ++ p.2.body.code)).isSome
    rw [this, toList_nums]
    simp only [List.map_cons, List.map_nil, List.nil_append, checkSeq, endPad, Bool.false_eq_true,
      ↓reduceIte, List.replicate_zero, resOk_num, Bool.and_true]
    have hs : resSub C.toTypeCtx [Ty.num p.2.sig.2] [Ty.num p.2.sig.2] = true :=
      resSub_num _ [p.2.sig.2]
    simp [hs, withWrites]
  · show Fold.forest (Fold.foldSeq Stack.oracle ⟨C, [], false⟩ []
      (p.2.sets.flatMap xsetCode ++ p.2.body.code)) = p.2.sets.map xsetTerm ++ [p.2.body.term]
    rw [← h1, hf, hfo, h3]
  · show Convert.forest tys d (p.2.sets.map xsetTerm ++ [p.2.body.term]) =
      .ok (p.2.sets.flatMap xsetStmts ++ p.2.body.stmts, [])
    rw [← h3, hcv, h4]
    simp [XTree.stmts, List.append_assoc]

theorem validate_xtrees (fs : List (String × XFnL)) (hlen : fs.length < 2 ^ 32)
    (hnd : (fs.map Prod.fst).Nodup) (hb : xlocalsBoundedL fs) (htys : xtypesOkL fs = true) :
    (validate? (xtreesModL fs)).isSome := by
  refine validate_bfns (toBs fs) (by simpa [toBs] using hlen)
    (by simpa [toBs, Function.comp_def] using hnd) ?_
  intro q hq
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
  exact xbody_ok fs hlen hb htys p hp

theorem decompile_xtrees (fs : List (String × XFnL)) (hlen : fs.length < 2 ^ 32)
    (hnd : (fs.map Prod.fst).Nodup) (hb : xlocalsBoundedL fs) (htys : xtypesOkL fs = true) :
    Convert.decompile (xtreesModL fs) = .ok (xtreesAstL fs) := by
  refine decompile_bfns (toBs fs) (by simpa [toBs] using hlen)
    (by simpa [toBs, Function.comp_def] using hnd) ?_
  intro q hq
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
  exact xbody_ok fs hlen hb htys p hp

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.XTreesP
