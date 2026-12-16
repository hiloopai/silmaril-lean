module

public import Silmaril.Calculi.SSABridge.Reflection.Defs
public import Silmaril.SSA.Isotope.LetIter.AbortSequence.Intrinsic.Thms
import Silmaril.Proofs.Calculi.SSABridge.Reflection.Quotients

/-! # The value and computation hom-sets of Neel Krishnaswami's term model -/

@[expose] public section

namespace Silmaril.Calculi.SSABridge.Reflection

open CategoryTheory Isotope.LetIter.LocallyNameless

local instance : EffectIteration Bool := EffectIteration.partiality Bool

variable {S : SSA.Sig} {ε : SSA.Eff} {Γ : SSA.Ctx S} {A : S.Ty}

/-- Surjectivity holds even before quotienting. -/
theorem encode_surjective : Function.Surjective (encode : SSA.Tm S ε Γ A → _) :=
  Proofs.Reflection.encode_surjective

theorem encodeClass_bijective : Function.Bijective (encodeClass : SourceClass ε Γ A → _) :=
  Proofs.Reflection.encodeClass_bijective

/-- Erasure is invertible on equation classes. The inverse needs no
specified representative or choice of hidden intermediate types from the caller. -/
noncomputable def classEquiv (ε : SSA.Eff) (Γ : SSA.Ctx S) (A : S.Ty) :
    SourceClass ε Γ A ≃ NativeClass ε Γ A :=
  Equiv.ofBijective encodeClass encodeClass_bijective

@[simp] theorem classEquiv_mk (a : SSA.Tm S ε Γ A) :
    classEquiv ε Γ A (Quotient.mk _ a) = nativeClass (encode a) := rfl

@[simp] theorem classEquiv_symm_mk (a : SSA.Tm S ε Γ A) :
    (classEquiv ε Γ A).symm (nativeClass (encode a)) = Quotient.mk _ a :=
  (classEquiv ε Γ A).symm_apply_apply (Quotient.mk _ a)

/-- For one input the pure source quotient is the actual value hom-set. -/
noncomputable def valueHomEquiv (X Y : SSA.Syn S) :
    (X ⟶ Y) ≃ NativeClass .pure [X] Y :=
  classEquiv .pure [X] Y

/-- The upper source quotient is the indexed computation hom-set. -/
noncomputable def computationHomEquiv (X Y : SSA.Syn S) :
    (SSA.Syn.K S).Hom X Y ≃ NativeClass .imp [X] Y :=
  classEquiv .imp [X] Y

/-- Native subsumption keeps the code and the purity threshold unchanged. -/
def includePure : NativeClass .pure Γ A → NativeClass .imp Γ A :=
  Quotient.map (fun t => ⟨t.val, t.prop.1.hasTypeEffect_top⟩) (fun _ _ h => h)

theorem includePure_injective : Function.Injective (includePure (Γ := Γ) (A := A)) := by
  rintro ⟨x⟩ ⟨y⟩ h
  have k := Quotient.exact h
  exact Quotient.sound k

theorem includePure_encode (v : SSA.Tm S .pure Γ A) :
    includePure (nativeClass (encode v)) = nativeClass (encode (v.up (ε := .imp))) :=
  congrArg nativeClass (Subtype.ext (toIter_up v).symm)

/-- The two hom-set equivalences intertwine the embedding of values. -/
theorem computationHomEquiv_pure {X Y : SSA.Syn S} (v : X ⟶ Y) :
    computationHomEquiv X Y ((SSA.Syn.K S).pure v) = includePure (valueHomEquiv X Y v) := by
  induction v using SSA.Syn.ind with
  | h v => exact (includePure_encode v).symm

end Silmaril.Calculi.SSABridge.Reflection
