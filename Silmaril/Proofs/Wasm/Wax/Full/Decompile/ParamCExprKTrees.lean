module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.CExprKTrees.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeRoundTrip.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.SourceModule.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesLowerBridge.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesPipeline.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesValid.Thms

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.CExprKTrees

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.CExprParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldSeqParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip
open Silmaril.Wasm.Wax.Full.Decompile.Param.FnBodyRoundTrip
open Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeRoundTrip
open Silmaril.Wasm.Wax.Full.Decompile.Param.CExprKTrees
open Silmaril.Wasm.Wax.Full.Decompile.Param.SourceModule
open Silmaril.Wasm.Wax.Full.Lex Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Proofs.Wasm.Wax.Full.LexInt.Steps

private theorem localName_zero : Convert.localName 0 = "x_0" := by
  simp only [Convert.localName, Nat.toString_eq_repr, Nat.repr_eq_ofList_toDigits,
    Nat.toDigits_zero]
  rfl

private theorem localName_one : Convert.localName 1 = "x_1" := by
  simp only [Convert.localName, Nat.toString_eq_repr, Nat.repr_eq_ofList_toDigits,
    Nat.toDigits_of_lt_base (show 1 < 10 by decide),
    show Nat.digitChar 1 = '1' from Nat.digitChar_eq_one.mpr rfl]
  rfl

private theorem typeName_zero : Convert.typeName 0 = "t_0" := by
  simp only [Convert.typeName, Nat.toString_eq_repr, Nat.repr_eq_ofList_toDigits,
    Nat.toDigits_zero]
  rfl

private theorem typeName_one : Convert.typeName 1 = "t_1" := by
  simp only [Convert.typeName, Nat.toString_eq_repr, Nat.repr_eq_ofList_toDigits,
    Nat.toDigits_of_lt_base (show 1 < 10 by decide),
    show Nat.digitChar 1 = '1' from Nat.digitChar_eq_one.mpr rfl]
  rfl

theorem wax_toC {t : Silmaril.Wasm.IntType} (k : KTree t) : (toC k).wax = k.wax := by
  induction k with
  | param k => rfl
  | lit b => rfl
  | bin o a b iha ihb => simp [toC, CExpr.wax, KTree.wax, iha, ihb]
  | call j a b iha ihb => simp [toC, CExpr.wax, CExpr.waxs, KTree.wax, iha, ihb]

theorem target_ktypeRT (t : Silmaril.Wasm.IntType) : (ktypeRT t).1.target = binTypeField t := by
  cases t <;> rfl

theorem target_kfnRT (i : Nat) (f : KFn) (name : String) :
    (kfnRT i f name).1.target = ktreeFnField i f name := by
  obtain ⟨t, k⟩ := f
  simp [kfnRT, ktreeFnField, fnSeg, fnTarget, fbWax, eStmt, wax_toC, expAttrs, localName_zero, localName_one]

theorem identOk_typeName (t : Silmaril.Wasm.IntType) :
    IdentOk (Convert.typeName (tyNum t)) '(' = true ∧
      IdentOk (Convert.typeName (tyNum t)) ' ' = true := by
  cases t
  · rw [tyNum, typeName_zero]; decide
  · rw [tyNum, typeName_one]; decide


theorem digit_ok {d : Char} (h : d.isDigit = true) :
    idCont d = true ∧ d.toNat < 128 ∧ d ≠ '\\' := by
  have h' : 48 ≤ d.toNat ∧ d.toNat ≤ 57 := by
    simp [Char.isDigit] at h
    exact ⟨h.1, h.2⟩
  have hk : d.toNat - 48 < 10 := by omega
  have hd : d = Char.ofNat (48 + (d.toNat - 48)) := by
    rw [show 48 + (d.toNat - 48) = d.toNat by omega, Char.ofNat_toNat]
  generalize d.toNat - 48 = k at hk hd
  subst hd
  revert k
  decide

theorem no_f_underscore : fixedTokens.all (fun p => !(p.1.toList.take 2 == ['f', '_'])) = true := by
  decide

theorem noLonger_fname (ds : List Char) (c : Char) : NoLonger ('f' :: '_' :: ds) c = true := by
  unfold NoLonger
  rw [List.all_eq_true]
  intro p hp
  have h := List.all_eq_true.mp no_f_underscore p hp
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true']
  right
  cases hpre : (('f' :: '_' :: ds) ++ [c]).isPrefixOf p.1.toList with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨u, hu⟩ := List.isPrefixOf_iff_prefix.mp hpre
    rw [← hu] at h
    simp at h

theorem not_fixed_fname (ds : List Char) :
    (fixedTokens.map (·.1)).contains (String.ofList ('f' :: '_' :: ds)) = false := by
  rw [Bool.eq_false_iff]
  intro hc
  simp only [List.contains_iff_mem, List.mem_map] at hc
  obtain ⟨p, hp, he⟩ := hc
  have h := List.all_eq_true.mp no_f_underscore p hp
  rw [he] at h
  simp at h

theorem identOk_fname (ds : List Char) (hd : ∀ d ∈ ds, d.isDigit = true) (c : Char)
    (hc : idCont c = false) :
    IdentOk (String.ofList ('f' :: '_' :: ds)) c = true := by
  have hall : ∀ d ∈ ds, idCont d = true ∧ d.toNat < 128 := fun d h =>
    ⟨(digit_ok (hd d h)).1, (digit_ok (hd d h)).2.1⟩
  simp only [IdentOk, String.toList_ofList, not_fixed_fname, noLonger_fname, hc]
  simp [List.all_eq_true, PlainStart]
  exact ⟨⟨⟨by decide, by decide⟩, by decide, (fun x hx => (hall x hx).1)⟩,
    (fun x hx => (hall x hx).2)⟩

theorem funcName_eq (i : Nat) :
    Convert.funcName i = String.ofList ('f' :: '_' :: Nat.toDigits 10 i) := by
  simp only [Convert.funcName, Nat.toString_eq_repr, Nat.repr_eq_ofList_toDigits]
  apply String.toList_inj.mp
  simp [String.toList_append]
  rfl

theorem identOk_funcName (i : Nat) : IdentOk (Convert.funcName i) ':' = true := by
  rw [funcName_eq]
  exact identOk_fname _ (fun d hd => Nat.isDigit_of_mem_toDigits (by decide) (by decide) hd) _
    (by decide)

theorem supported_ktreesRts (fs : List (String × KFn)) :
    ∀ p ∈ ktreesRts fs, FieldRT p.1 p.2 ∨ SupportedFn p := by
  have hty : ∀ t, FieldRT (ktypeRT t).1 (ktypeRT t).2 := fun t =>
    fieldRT_typeDecl _ _ _ (identOk_typeName t).2
  intro p hp
  simp only [ktreesRts, List.mem_cons, List.mem_map] at hp
  rcases hp with rfl | rfl | ⟨⟨⟨name, t, k⟩, i⟩, _, rfl⟩
  · exact .inl (hty _)
  · exact .inl (hty _)
  · exact .inr ⟨some name, Convert.funcName i, Convert.typeName (tyNum t), t, eStmt (toC k), [],
      identOk_funcName i, (identOk_typeName t).1,
      by simp [SupportedStmt], rfl⟩

theorem targets_ktreesRts (fs : List (String × KFn)) :
    (ktreesRts fs).map (fun p => p.1.target) = ktreesAst fs := by
  simp [ktreesRts, ktreesAst, target_ktypeRT, target_kfnRT, Function.comp_def]

theorem parseString_render (fs : List (String × KFn)) :
    ∃ s p, Render.render (ktreesAst fs) = .ok s ∧ parseString s = .ok p ∧
      relocModule Loc.dummy p = ktreesAst fs := by
  have h := parseString_render_module (ktreesRts fs) (supported_ktreesRts fs)
  rwa [targets_ktreesRts] at h

theorem same_of_reloc {p a : Module Loc} (h : relocModule Loc.dummy p = a) : SameUpToLoc p a :=
  (sameUpToLoc_iff Loc.dummy).2 (by rw [h, ← h, relocModule_relocModule])

theorem lower_resolve_validate (fs : List (String × KFn)) (hnd : (fs.map Prod.fst).Nodup)
    (hcalls : callsOk fs = true)
    (hd : ∀ p ∈ fs, p.2.2.elabDepth ≤ 99999 ∧ p.2.2.depth + 2 ≤ Lower.dispatchFuel)
    {p : Module Loc} (hp : relocModule Loc.dummy p = ktreesAst fs) :
    ∃ o, Lower.lowerModule p = .ok (ktreesLowered fs) ∧
      Resolve.module_ {} (ktreesLowered fs) = .ok o ∧ ∀ cd, Pipeline.validate cd o = .ok () := by
  have ht := (ktreesTyped_iff fs).2 hcalls
  obtain ⟨o, ho⟩ := resolve_ktreesLowered_typed fs ht
  exact ⟨o, lowerKTrees_of_ktreesElabsTo fs hnd (fun q hq => (hd q hq).2)
    (ktreesElabsTo_of_depth fs hcalls (fun q hq => (hd q hq).1)) p (same_of_reloc hp), ho,
    fun cd => (validate_ktrees_iff fs ht cd ho).2 hnd⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.CExprKTrees
