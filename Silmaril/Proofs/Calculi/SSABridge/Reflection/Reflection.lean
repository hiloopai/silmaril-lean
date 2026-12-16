module

public import Silmaril.Calculi.SSABridge.Reflection.Coherence
public import Silmaril.Calculi.SSABridge.Equations.Thms
import Silmaril.Proofs.Calculi.SSABridge.Reflection.Uniformity
import Silmaril.Proofs.Calculi.SSABridge.Reflection.Structural
import Silmaril.Proofs.Calculi.SSABridge.Reflection.Sequencing
import Silmaril.Proofs.Calculi.SSABridge.Reflection.Iteration

/-! # Reflect the two native closures through the intrinsic term quotient -/

public section

namespace Silmaril.Calculi.SSABridge.Proofs.Reflection

open Isotope LetIter.LocallyNameless

variable {S : SSA.Sig} {n : Nat} {β : BoundCtx (Ty S.Base) n}
  {a b : Tm Empty (Op S) n} {T : Ty S.Base}

private theorem core (h : CoreAxiom false a b)
    (ha : HasType (Op S) .nil β a T) (hb : HasType (Op S) .nil β b T) : Lifts β a b T := by
  intro Γ ρ e
  have l := ha.renameAlong e
  have r := hb.renameAlong e
  cases h.rename ρ with
  | structural h => exact structural h l r
  | sequencing h => exact sequencing h l
  | iteration h => exact iteration h l r

private theorem historical (h : Equiv false .nil β a b T) : Lifts β a b T := by
  induction h with
  | refl h => exact Lifts.refl h
  | symm _ ih => exact fun e => (ih e).symm
  | trans _ _ ih ik => exact fun e => (ih e).trans (ik e)
  | op _ ih => exact Lifts.op ih
  | let₁ _ _ ih ik => exact Lifts.let₁ ih ik
  | unit => exact Lifts.refl .unit
  | pair _ _ ih ik => exact Lifts.pair ih ik
  | let₂ _ _ ih ik => exact Lifts.let₂ ih ik
  | inl _ ih => exact Lifts.inl ih
  | inr _ ih => exact Lifts.inr ih
  | case _ _ _ ih ik ij => exact Lifts.cases ih ik ij
  | abort _ ih => exact Lifts.abort ih
  | iter _ _ ih ik => exact Lifts.iter ih ik
  | ax h l r => exact core h l r
  | uniformity ha hh hp hb hb' _ ih => exact Lifts.uniformity ha hh hp hb hb' ih

private theorem sequence (h : HasType (Op S) .nil β a Silmaril.empty) :
    Lifts β (.abort a) (.let₁ a (.abort (.bv 0))) T := by
  intro Γ ρ e
  obtain ⟨x, hx⟩ := rep (h.renameAlong e)
  exact lift_of (.abort_bind x) (congrArg Tm.abort hx) (congrArg (fun y => y.let₁ (.abort (.bv 0))) hx)

private theorem closed : Refinement.Closed false .nil (AbortSequence .nil) (Lifts (S := S)) where
  equiv := historical
  primitive h _ _ := by
    cases h with
    | sequence ha => exact sequence ha
    | unsequence ha => exact fun e => (sequence ha e).symm
  trans h k := fun e => (h e).trans (k e)
  op := Lifts.op
  let₁ := Lifts.let₁
  pair := Lifts.pair
  let₂ := Lifts.let₂
  inl := Lifts.inl
  inr := Lifts.inr
  case := Lifts.cases
  abort := Lifts.abort
  iter := Lifts.iter

theorem reflects {Γ : SSA.Ctx S} {A : S.Ty} {x y : SSA.Tm S .imp Γ A}
    (h : AbortEquiv false .nil (context Γ) (toIter x) (toIter y) (typeCode A)) : SSA.Eqv x y := by
  have k := Refinement.least closed h (BoundCtx.Ren.id (context Γ))
  rw [sourceType_typeCode] at k
  exact k.eqv (Tm.rename_id _).symm (Tm.rename_id _).symm

end Silmaril.Calculi.SSABridge.Proofs.Reflection
