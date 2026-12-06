module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.NumSig.Defs

@[expose] public section

/-! # Proofs: the production type section on numeric signatures

* `rollGroup_sig`: the production `Context.rollGroup` of a signature's rec group is `[sigDef s]`
  in any context. A numeric signature has no type indices, so lifting (`liftSub`), rolling
  (`rollrt`) and substitution (`substAll`) leave it unchanged (`subst_nums`).
* `subOk_sig`: the production subtype check (`SubTypeOkAt.check`) accepts it in any context, at any
  position. Its closed composite type is `func (nums params) (nums [result])` (`closeComp_sig`),
  and every numeric type is well-formed (`tyChk_nums`).
* `typesCheck_sigs`: induction over the list for production `typesCheck?`.
* `funcOfDef_sig`: unrolling `sigDef s` gives back `(nums params, nums [result])`.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumSigP

open Silmaril.Wasm Silmaril.Wasm.Validation Silmaril.Wasm.Wax.Full.Decompile.Param

theorem liftResult_nums (l : List NumType) : liftResult (l.map (ValType.num ·)) = nums l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [liftResult, List.map_map] at ih ⊢; simp [nums, ih]; rfl

theorem subst_nums (σ : Subst) (l : List NumType) : (nums l).subst σ = nums l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [nums, List.map_cons, Ty.ofList_cons, Ty.subst] at ih ⊢; rw [ih]

theorem subst_sigCSub (σ : Subst) (s : NumSig) : (sigCSub s).subst σ = sigCSub s := by
  simp only [sigCSub, Ty.subst, subst_nums]

theorem lift_sigSub (s : NumSig) : liftSub (sigSub s) = sigCSub s := by
  simp only [liftSub, sigSub, liftComp, liftResult_nums, sigCSub, List.map_nil, Ty.ofList_nil]
  rfl

theorem rollGroup_sig (C : Context) (s : NumSig) : C.rollGroup (sigRec s) = [sigDef s] := by
  simp only [Context.rollGroup, sigRec, liftRec, List.map_cons, List.map_nil, lift_sigSub,
    Ty.ofList_cons, Ty.ofList_nil, rolldt, rollrt, Ty.subst, subst_sigCSub]
  show [Ty.substAll (Ty.defn (Ty.group (Ty.cons (sigCSub s) Ty.nil)) 0) _] = _
  simp only [Ty.substAll, Ty.subst, subst_sigCSub]
  rfl

theorem closeComp_sig (C : Context) (s : NumSig) :
    C.closeComp (sigSub s).body = .func (nums s.1) (nums [s.2]) := by
  have h1 := liftResult_nums s.1
  have h2 : liftResult [ValType.num s.2] = nums [s.2] := rfl
  simp only [Context.closeComp, sigSub, liftComp, h1, h2, Ty.substAll, Ty.subst, subst_nums]

theorem tyChk_nums (Δ : TypeCtx) (l : List NumType) : tyChk Δ false (nums l) 0 = true := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [nums, List.map_cons, Ty.ofList_cons] at ih ⊢
    simp only [tyChk, ih, Bool.and_true]
    cases a with
    | int t => cases t <;> rfl
    | float t => cases t <;> rfl

theorem subOk_sig (C : Context) (s : NumSig) (x : Nat) :
    SubTypeOkAt.check C (sigSub s) x = true := by
  have h := closeComp_sig C s
  simp only [sigSub] at h
  simp only [SubTypeOkAt.check, sigSub, h, TyOk.check, tyChk, tyChk_nums, Bool.and_self]

theorem typesCheck_sigs : ∀ (sigs : List NumSig) (C : Context),
    typesCheck? RecTypeOkAt.check C (sigs.map sigRec) = some (sigs.map sigDef)
  | [], _ => rfl
  | s :: ss, C => by
    simp only [List.map_cons, typesCheck?, rollGroup_sig]
    have hr : RecTypeOkAt.check { C with types := C.types ++ [sigDef s] } (sigRec s).types
        C.types.length = true := by
      simp only [sigRec, RecTypeOkAt.check, subOk_sig, Bool.and_true]
    simp only [hr, ↓reduceIte]
    rw [typesCheck_sigs ss]
    rfl

theorem expand_sig (s : NumSig) : (sigDef s).expand? = some (.func (nums s.1) (nums [s.2])) := by
  simp only [sigDef, DefType.expand?, unrolldt, unrollrt, Ty.subst, subst_sigCSub]
  rfl

theorem funcOfDef_sig (s : NumSig) : funcOfDef? (sigDef s) = some (nums s.1, nums [s.2]) := by
  simp only [funcOfDef?, sigDef, DefType.expand?, unrolldt, unrollrt, Ty.subst, subst_sigCSub]
  rfl

theorem type_sigs (sigs : List NumSig) (i : Nat) (h : i < 2 ^ 32) :
    ({ types := sigs.map sigDef } : Context).type? ⟨⟨i, h⟩⟩ = sigs[i]?.map sigDef := by
  simp [Context.type?, Idx.toNat, List.getElem?_map]

theorem funcBody_local (C : Context) (ps rs : List CValType) (k : Nat) :
    (C.funcBody ps rs []).locals[k]? = ps[k]?.map (⟨.set, ·⟩) := by
  simp [Context.funcBody, List.getElem?_map]

theorem toList_nums (l : List NumType) : (nums l).toList = l.map (Ty.num ·) := by
  simp [nums]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumSigP
