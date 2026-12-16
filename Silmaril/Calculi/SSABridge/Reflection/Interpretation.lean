module

public import Silmaril.Calculi.SSABridge.Reflection.Quotients

/-! # Interpret native LetIter in Neel Krishnaswami's indexed models -/

@[expose] public section

namespace Silmaril.Calculi.SSABridge.Reflection

open CategoryTheory Isotope.LetIter.LocallyNameless

local instance : EffectIteration Bool := EffectIteration.partiality Bool

universe u v w

variable {S : SSA.Sig} {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V]
  [SSA.Distributive V] {K : SSA.IndexedElgotFreyd.{w} V} (I : SSA.Interp S K)
  {Γ : SSA.Ctx S} {A : S.Ty}

/-- Interpretation of a native equation class in any indexed model.
Read back the intrinsic class and apply source soundness. -/
noncomputable def interpret (c : NativeClass .imp Γ A) : K.Hom (I.ctx Γ) (I.ty A) :=
  Quotient.lift I.interp (fun _ _ h => I.sound h) ((classEquiv .imp Γ A).symm c)

/-- Compute with *any* intrinsic representative. -/
@[simp] theorem interpret_encode (a : SSA.Tm S .imp Γ A) :
    interpret I (nativeClass (encode a)) = I.interp a := by
  rw [interpret, classEquiv_symm_mk]
  rfl

theorem interpret_includePure (v : SSA.Tm S .pure Γ A) :
    interpret I (includePure (nativeClass (encode v))) = K.pure (I.interpP v) := by
  rw [includePure_encode, interpret_encode, I.interp_up]

/-- A single interpretation separates the full native quotient. -/
theorem interpret_termModel_injective :
    Function.Injective (interpret (SSA.Syn.interp S) (Γ := Γ) (A := A)) := by
  apply Function.Injective.comp _ (classEquiv .imp Γ A).symm.injective
  rintro ⟨x⟩ ⟨y⟩ h
  exact Quotient.sound (SSA.Syn.interp_eq_iff.mp h)

/-- Native typing at a specified interface. -/
abbrev Typed (Γ : SSA.Ctx S) (t : Tm Empty (Op S) Γ.length) (A : S.Ty) :=
  HasType (Op S) .nil (context Γ) t (typeCode A)

variable {t s : Tm Empty (Op S) Γ.length}

/-- Evaluate arbitrary positional code. A typing proposition suffices. -/
noncomputable def eval (ht : Typed Γ t A) : K.Hom (I.ctx Γ) (I.ty A) :=
  interpret I (nativeClass (ε := .imp) ⟨t, ht.hasTypeEffect_top⟩)

theorem eval_as (ht : Typed Γ t A) (a : SSA.Tm S .imp Γ A) (h : toIter a = t) :
    eval I ht = I.interp a := by
  subst t
  exact interpret_encode I a

/-- No choice of typing at internal nodes is visible. -/
@[simp] theorem eval_toIter {ε : SSA.Eff} (a : SSA.Tm S ε Γ A) :
    eval I (toIter_typed a) = I.interp a := by
  cases ε with
  | imp => exact eval_as I _ a rfl
  | pure => exact (eval_as I _ a.up (toIter_up a)).trans ((I.interp_up a).trans (I.interp_pure a).symm)

theorem eval_sound (ht : Typed Γ t A) (hs : Typed Γ s A)
    (h : AbortEquiv false .nil (context Γ) t s (typeCode A)) :
    eval I ht = eval I hs :=
  congrArg (interpret I) (Quotient.sound h)

/-- The kernel of the term-model interpretation on arbitrary native code. -/
theorem eval_termModel_eq_iff (ht : Typed Γ t A) (hs : Typed Γ s A) :
    eval (SSA.Syn.interp S) ht = eval (SSA.Syn.interp S) hs ↔
      AbortEquiv false .nil (context Γ) t s (typeCode A) :=
  ⟨fun h => Quotient.exact (interpret_termModel_injective h), eval_sound _ ht hs⟩

end Silmaril.Calculi.SSABridge.Reflection
