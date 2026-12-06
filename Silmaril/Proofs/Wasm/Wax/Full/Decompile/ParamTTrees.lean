module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.TTrees.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamBodies
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamWrites

@[expose] public section

/-! # Proofs: production decompile of modules whose trees use `local.tee`

* **Writes are to existing locals** (`ws_lt`): every local a well-typed tree writes is below
  `ps.length`. This discharges production's `localsOk` on block and `if` bodies.
* **Reification** (`reifies_ttree`): every well-typed tree is `ReifiesW` with its writes
  `TTree.ws` and its conversion `TTree.pw`. This holds in any context whose locals are `ps`,
  all `set`. Each node is a `reifiesW_*` combinator of `ParamWrites`, and `tee` is
  `reifiesW_tee`.
* **Bodies** (`tbody_ok`): write statements by `reifiesS_set`, composed with the value by
  `forest_seq`, give `BodyOk`.
* **Module** (`decompile_ttrees`, `validate_ttrees`): the generic `decompile_bfns` /
  `validate_bfns` of `ParamBodies`, with no module plumbing of its own.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.TTreesP

open Silmaril.Wasm Silmaril.Wasm.Validation Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ReifyP
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumSigP
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.WritesP
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.BodiesP (BodyOk bodyOf bodyOf_local
  decompile_bfns validate_bfns)
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ETreesP (idx_eq localTy_eq)

/-- **Every local a well-typed tree writes exists.** -/
theorem ws_lt (ps : List NumType) : ∀ (e : TTree) (r : NumType), e.ty? ps = some r →
    ∀ k ∈ e.ws, k < ps.length
  | .local _, _, _, _, hk | .int _ _, _, _, _, hk | .flt _ _, _, _, _, hk => by
    simp [TTree.ws] at hk
  | .tee j a, r, h, k, hk => by
    simp only [TTree.ty?] at h
    split at h
    · rename_i t hj
      split at h
      · rename_i ha
        simp only [TTree.ws, List.mem_append, List.mem_singleton] at hk
        rcases hk with hk | rfl
        · exact ws_lt ps a t ha k hk
        · exact (List.getElem?_eq_some_iff.mp hj).1
      · cases h
    · cases h
  | .bin _ _ a b, r, h, k, hk | .fbin _ _ a b, r, h, k, hk | .icmp _ _ a b, r, h, k, hk
  | .fcmp _ _ a b, r, h, k, hk => by
    simp only [TTree.ty?] at h
    split at h
    · rename_i hab
      simp only [TTree.ws, List.mem_append] at hk
      rcases hk with hk | hk
      · exact ws_lt ps a _ hab.1 k hk
      · exact ws_lt ps b _ hab.2 k hk
    · cases h
  | .eqz _ a, r, h, k, hk | .funop _ _ a, r, h, k, hk => by
    simp only [TTree.ty?] at h
    split at h
    · rename_i ha
      exact ws_lt ps a _ ha k hk
    · cases h
  | .sel a b c, r, h, k, hk => by
    simp only [TTree.ty?] at h
    split at h
    · rename_i nt ha
      split at h
      · rename_i hbc
        simp only [TTree.ws, List.mem_append] at hk
        rcases hk with (hk | hk) | hk
        · exact ws_lt ps a _ ha k hk
        · exact ws_lt ps b _ hbc.1 k hk
        · exact ws_lt ps c _ hbc.2 k hk
      · cases h
    · cases h
  | .block _ _, _, _, _, hk => by simp [TTree.ws] at hk
  | .ite _ c _ _, r, h, k, hk => by
    simp only [TTree.ty?] at h
    split at h
    · rename_i hcab
      exact ws_lt ps c _ hcab.1 k hk
    · cases h

/-- Production's `localsOk` on the writes of a well-typed tree. -/
theorem localsOk_ws (ps : List NumType) (C : Context)
    (hloc : ∀ k : Nat, C.locals[k]? = (ps[k]?).map fun nt => (⟨.set, Ty.num nt⟩ : LocalType))
    (e : TTree) (r : NumType) (h : e.ty? ps = some r) : localsOk C e.ws = true := by
  unfold localsOk
  rw [List.all_eq_true]
  intro k hk
  rw [hloc, List.getElem?_eq_getElem (ws_lt ps e r h k hk)]
  rfl

/-- **Every well-typed tree is reified with its writes**, in any context whose locals are `ps`,
all `set`. -/
theorem reifies_ttree (ps : List NumType) (hps : ps.length < 2 ^ 32) : ∀ (C : Context),
    (∀ k : Nat, C.locals[k]? = (ps[k]?).map fun nt => (⟨.set, Ty.num nt⟩ : LocalType)) →
    ∀ (e : TTree) (r : NumType), e.ty? ps = some r → ReifiesW C e.code r e.ws e.term e.pw.1 e.pw.2
  | C, hloc, .local k, r, h => by
    simp only [TTree.ty?] at h
    have hk : k < 2 ^ 32 := by have := (List.getElem?_eq_some_iff.mp h).1; omega
    have hl : C.locals[k]? = some ⟨.set, Ty.num r⟩ := by rw [hloc, h]; rfl
    have := reifiesW_of_reifiesP (reifiesP_of_reifies (reifies_local C k hk r hl))
    simp only [TTree.code, TTree.term, TTree.pw, TTree.ws, idx_eq k hk]
    exact this
  | C, _, .int t b, r, h => by
    simp only [TTree.ty?, Option.some.injEq] at h
    subst h
    exact reifiesW_of_reifiesP (reifiesP_of_reifies (reifies_int C t b))
  | C, _, .flt t b, r, h => by
    simp only [TTree.ty?, Option.some.injEq] at h
    subst h
    exact reifiesW_of_reifiesP (reifiesP_of_reifies (reifies_float C t b))
  | C, hloc, .tee k a, r, h => by
    simp only [TTree.ty?] at h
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
        have := reifiesW_tee ⟨⟨k, hk⟩⟩ hl (reifies_ttree ps hps C hloc a t ha)
        simp only [TTree.code, TTree.term, TTree.pw, TTree.ws, idx_eq k hk]
        exact this
      · cases h
    · cases h
  | C, hloc, .bin t o a b, r, h => by
    simp only [TTree.ty?] at h
    split at h
    · rename_i hab
      simp only [Option.some.injEq] at h
      subst h
      exact reifiesW_bin o (reifies_ttree ps hps C hloc a _ hab.1)
        (reifies_ttree ps hps C hloc b _ hab.2)
    · cases h
  | C, hloc, .fbin t o a b, r, h => by
    simp only [TTree.ty?] at h
    split at h
    · rename_i hab
      simp only [Option.some.injEq] at h
      subst h
      exact reifiesW_fbin o (reifies_ttree ps hps C hloc a _ hab.1)
        (reifies_ttree ps hps C hloc b _ hab.2)
    · cases h
  | C, hloc, .icmp t o a b, r, h => by
    simp only [TTree.ty?] at h
    split at h
    · rename_i hab
      simp only [Option.some.injEq] at h
      subst h
      exact reifiesW_icmp o (reifies_ttree ps hps C hloc a _ hab.1)
        (reifies_ttree ps hps C hloc b _ hab.2)
    · cases h
  | C, hloc, .fcmp t o a b, r, h => by
    simp only [TTree.ty?] at h
    split at h
    · rename_i hab
      simp only [Option.some.injEq] at h
      subst h
      exact reifiesW_fcmp o (reifies_ttree ps hps C hloc a _ hab.1)
        (reifies_ttree ps hps C hloc b _ hab.2)
    · cases h
  | C, hloc, .eqz t a, r, h => by
    simp only [TTree.ty?] at h
    split at h
    · rename_i ha
      simp only [Option.some.injEq] at h
      subst h
      exact reifiesW_eqz (reifies_ttree ps hps C hloc a _ ha)
    · cases h
  | C, hloc, .funop t o a, r, h => by
    simp only [TTree.ty?] at h
    split at h
    · rename_i ha
      simp only [Option.some.injEq] at h
      subst h
      exact reifiesW_funop o (reifies_ttree ps hps C hloc a _ ha)
    · cases h
  | C, hloc, .sel a b c, r, h => by
    simp only [TTree.ty?] at h
    split at h
    · rename_i nt ha
      split at h
      · rename_i hbc
        simp only [Option.some.injEq] at h
        subst h
        exact reifiesW_select (reifies_ttree ps hps C hloc a _ ha)
          (reifies_ttree ps hps C hloc b _ hbc.1) (reifies_ttree ps hps C hloc c _ hbc.2)
      · cases h
    · cases h
  | C, hloc, .block t e, r, h => by
    simp only [TTree.ty?] at h
    split at h
    · rename_i he
      simp only [Option.some.injEq] at h
      subst h
      exact reifiesW_block (reifies_ttree ps hps (C.withLabel [Ty.num t]) hloc e _ he)
        (localsOk_ws ps C hloc e _ he)
    · cases h
  | C, hloc, .ite t c a b, r, h => by
    simp only [TTree.ty?] at h
    split at h
    · rename_i hcab
      simp only [Option.some.injEq] at h
      subst h
      exact reifiesW_if (reifies_ttree ps hps C hloc c _ hcab.1)
        (reifies_ttree ps hps (C.withLabel [Ty.num t]) hloc a _ hcab.2.1)
        (reifies_ttree ps hps (C.withLabel [Ty.num t]) hloc b _ hcab.2.2)
        (localsOk_ws ps C hloc a _ hcab.2.1) (localsOk_ws ps C hloc b _ hcab.2.2)
    · cases h

/-! ## Bodies and the module -/

/-- **A well-typed write statement is a statement**: the tree's prefix, then `x_k = w`, writing
the tree's locals and then `k`. -/
theorem reifies_tset (f : TFnL) (hps : (f.sig.1 ++ f.locals).length < 2 ^ 32) (C : Context)
    (hloc : ∀ k : Nat,
      C.locals[k]? = ((f.sig.1 ++ f.locals)[k]?).map fun nt => (⟨.set, Ty.num nt⟩ : LocalType))
    (w : Nat × TTree) (hw : tsetOk f.sig.1 f.locals w = true) :
    ReifiesS C (tsetCode w) (w.2.ws ++ [w.1]) (tsetTerm w) w.2.pw.1 (setWax w.1 w.2.pw.2) := by
  obtain ⟨k, e⟩ := w
  unfold tsetOk at hw
  split at hw
  · rename_i t ht
    have he : e.ty? (f.sig.1 ++ f.locals) = some t := by simpa using hw
    rw [localTy_eq] at ht
    have hk : k < 2 ^ 32 := by have := (List.getElem?_eq_some_iff.mp ht).1; omega
    have hl : C.locals[(⟨⟨k, hk⟩⟩ : LocalIdx).toNat]? = some ⟨.set, Ty.num t⟩ := by
      show C.locals[k]? = _
      rw [hloc, ht]; rfl
    have := reifiesS_set ⟨⟨k, hk⟩⟩ hl (reifies_ttree _ hps C hloc e t he)
    simp only [tsetCode, tsetTerm, idx_eq k hk]
    exact this
  · cases hw

/-- The write statements of a function, as reified statements in order. -/
theorem reifies_tsets (f : TFnL) (hps : (f.sig.1 ++ f.locals).length < 2 ^ 32) (C : Context)
    (hloc : ∀ k : Nat,
      C.locals[k]? = ((f.sig.1 ++ f.locals)[k]?).map fun nt => (⟨.set, Ty.num nt⟩ : LocalType)) :
    ∀ ws : List (Nat × TTree), (∀ w ∈ ws, tsetOk f.sig.1 f.locals w = true) →
      ∃ ss : List (ReifiedS C), ss.flatMap (·.code) = ws.flatMap tsetCode ∧
        ss.map (·.term) = ws.map tsetTerm ∧
        ss.flatMap (fun s => s.pre ++ [s.wax]) = ws.flatMap tsetStmts
  | [], _ => ⟨[], rfl, rfl, rfl⟩
  | w :: ws, h => by
    obtain ⟨ss, h1, h3, h4⟩ := reifies_tsets f hps C hloc ws fun x hx =>
      h x (List.mem_cons_of_mem w hx)
    refine ⟨⟨_, _, _, _, _, reifies_tset f hps C hloc w (h w List.mem_cons_self)⟩ :: ss,
      ?_, ?_, ?_⟩
    · simp [h1]
    · simp [h3]
    · simp only [List.flatMap_cons, h4]; rfl

/-- The functions as `BFn`s. -/
def toBs (fs : List (String × TFnL)) : List (String × BFn) := fs.map fun p => (p.1, p.2.toB)

/-- **Each body is `BodyOk`**: production validation succeeds, the fold gives one arity-0 entry
per write statement then the value, and the forest converts to the statements. -/
theorem tbody_ok (fs : List (String × TFnL)) (hb : tlocalsBoundedL fs)
    (htys : ttypesOkL fs = true) (p : String × TFnL) (hm : p ∈ fs) :
    BodyOk (toBs fs) p.2.toB := by
  have hps : (p.2.sig.1 ++ p.2.locals).length < 2 ^ 32 := by
    rw [List.length_append]; exact hb p hm
  have hall := List.all_eq_true.mp htys p hm
  simp only [Bool.and_eq_true, beq_iff_eq] at hall
  obtain ⟨hsets, hty⟩ := hall
  let C := bodyOf (toBs fs) p.2.toB
  have hloc := bodyOf_local (toBs fs) p.2.toB
  have hr := reifies_ttree _ hps C hloc p.2.body p.2.sig.2 hty
  obtain ⟨ss, h1, h3, h4⟩ := reifies_tsets p.2 hps C hloc p.2.sets
    (fun w hw => List.all_eq_true.mp hsets w hw)
  obtain ⟨hc, hf, hfo, hcv⟩ := forest_seq ss hr
  refine ⟨?_, ?_, fun tys d => ?_⟩
  · have := hc [] (some (nums [p.2.sig.2]).toList) []
    rw [h1, List.append_nil] at this
    show (checkSeq atomC tyOkC C [] false (some (nums [p.2.sig.2]).toList)
      (p.2.sets.flatMap tsetCode ++ p.2.body.code)).isSome
    rw [this, toList_nums]
    simp only [List.map_cons, List.map_nil, List.nil_append, checkSeq, endPad, Bool.false_eq_true,
      ↓reduceIte, List.replicate_zero, resOk_num, Bool.and_true]
    have hs : resSub C.toTypeCtx [Ty.num p.2.sig.2] [Ty.num p.2.sig.2] = true :=
      resSub_num _ [p.2.sig.2]
    simp [hs, withWrites]
  · show Fold.forest (Fold.foldSeq Stack.oracle ⟨C, [], false⟩ []
      (p.2.sets.flatMap tsetCode ++ p.2.body.code)) = p.2.sets.map tsetTerm ++ [p.2.body.term]
    rw [← h1, hf, hfo, h3]
  · show Convert.forest tys d (p.2.sets.map tsetTerm ++ [p.2.body.term]) =
      .ok (p.2.sets.flatMap tsetStmts ++ p.2.body.stmts, [])
    rw [← h3, hcv, h4]
    simp [TTree.stmts, List.append_assoc]

theorem validate_ttrees (fs : List (String × TFnL)) (hlen : fs.length < 2 ^ 32)
    (hnd : (fs.map Prod.fst).Nodup) (hb : tlocalsBoundedL fs) (htys : ttypesOkL fs = true) :
    (validate? (ttreesModL fs)).isSome := by
  refine validate_bfns (toBs fs) (by simpa [toBs] using hlen)
    (by simpa [toBs, Function.comp_def] using hnd) ?_
  intro q hq
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
  exact tbody_ok fs hb htys p hp

theorem decompile_ttrees (fs : List (String × TFnL)) (hlen : fs.length < 2 ^ 32)
    (hnd : (fs.map Prod.fst).Nodup) (hb : tlocalsBoundedL fs) (htys : ttypesOkL fs = true) :
    Convert.decompile (ttreesModL fs) = .ok (ttreesAstL fs) := by
  refine decompile_bfns (toBs fs) (by simpa [toBs] using hlen)
    (by simpa [toBs, Function.comp_def] using hnd) ?_
  intro q hq
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
  exact tbody_ok fs hb htys p hp

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.TTreesP
