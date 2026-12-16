module

public import Silmaril.SSA.StrongIndexed.Closed.Bicartesian
public import Silmaril.SSA.StrongIndexed.Closed.Hom
import Silmaril.Proofs.SSA.StrongIndexed.Closed.Contexts

/-!
# The algebra model over a cartesian closed base

The computation objects are Mathlib Eilenberg–Moore algebras. Composition
is contextual composition transported through the equalizer representation.
Ordinary coequalizers supply both copowers and sums.
-/

@[expose] public section

namespace Silmaril.SSA.StrongIndexed.Closed

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits
open _root_.SSA (StrongMonad Distributive Model)

universe u v
variable {V : Type (max u v)} [Category.{v} V] [CartesianMonoidalCategory V]
  [MonoidalClosed V] [HasEqualizers V] {T : StrongMonad V} {Γ : V} {P Q R : T.toMonad.Algebra}

noncomputable def ctxComp (f : Γ ⟶ hom P Q) (g : Γ ⟶ hom Q R) : Γ ⟶ hom P R :=
  (decode P R Γ).symm (comp (decode _ _ Γ f) (decode _ _ Γ g))

noncomputable def ordinary (f : P ⟶ Q) : 𝟙_ V ⟶ hom P Q :=
  (decode _ _ _).symm (const (𝟙_ V) f)

@[simp] theorem decode_ctxComp (f : Γ ⟶ hom P Q) (g : Γ ⟶ hom Q R) :
    decode P R Γ (ctxComp f g) = comp (decode _ _ Γ f) (decode _ _ Γ g) :=
  Equiv.apply_symm_apply _ _

@[simp] theorem decode_ordinary (f : P ⟶ Q) :
    decode _ _ Γ (toUnit Γ ≫ ordinary f) = const Γ f := by
  simp [ordinary, decode_comp]

variable [Distributive V] (T) [HasCoequalizers T.toMonad.Algebra]

attribute [local instance] binaryCoproducts

/-- One-sided algebra model with free unit and terminal answer. -/
@[implicit_reducible] noncomputable def model : Model V where
  Obj := T.toMonad.Algebra
  hom P Q := hom P Q
  id P := ordinary (𝟙 P)
  comp := ctxComp (T := T)
  reidx_comp u f g := by
    apply (decode ..).injective
    simp [decode_comp, reidx_comp]
  id_comp f := by
    apply (decode ..).injective
    apply Subtype.ext
    simp
  comp_id f := by
    apply (decode ..).injective
    apply Subtype.ext
    simp
  assoc f g h := by
    apply (decode ..).injective
    simp [assoc]
  I := T.toMonad.free.obj (𝟙_ V)
  R := trivialAlg T
  prod := fun P Q => P ⨯ Q
  pfst _ _ := ordinary prod.fst
  psnd _ _ := ordinary prod.snd
  pair f g := (decode ..).symm (pair (decode _ _ _ f) (decode _ _ _ g))
  pair_fst f g := by apply (decode ..).injective; simp
  pair_snd f g := by apply (decode ..).injective; simp
  pair_ext hf hs := by
    apply (decode ..).injective
    simp only [ctxComp, Equiv.apply_eq_iff_eq, decode_ordinary] at hf hs
    exact pair_ext hf hs
  top := trivialAlg T
  bang P := (decode ..).symm (bang _ P)
  top_ext f g := (decode ..).injective (bang_ext _ _)
  coprod := fun P Q => P ⨿ Q
  cinl _ _ := ordinary coprod.inl
  cinr _ _ := ordinary coprod.inr
  copair f g := (decode ..).symm (copair (decode _ _ _ f) (decode _ _ _ g))
  inl_copair f g := by apply (decode ..).injective; simp
  inr_copair f g := by apply (decode ..).injective; simp
  copair_ext hl hr := by
    apply (decode ..).injective
    simp only [ctxComp, Equiv.apply_eq_iff_eq, decode_ordinary] at hl hr
    exact copair_ext hl hr
  empty := T.toMonad.free.obj Distributive.zero
  init Q := (decode ..).symm (init _ Q)
  empty_ext f g := (decode ..).injective (init_ext _ _)
  pow := power (T := T)
  ev A Q := (decode ..).symm (eval A Q)
  cur g := (decode ..).symm ((flatten ..).symm ((exchange ..).symm (decode _ _ _ g)))
  cur_ev g := by
    apply (decode ..).injective
    simp [decode_comp, Proofs.power_comp]
  pow_ext h := by
    simpa only [ctxComp, Equiv.apply_eq_iff_eq, decode_comp, Equiv.apply_symm_apply,
      Proofs.power_comp] using h
  cop A P := copower A P
  inn A P := (decode ..).symm (coeval A P)
  cocur g := (decode ..).symm ((uncop ..).symm (decode _ _ _ g))
  inn_cocur g := by
    apply (decode ..).injective
    simp [decode_comp, Proofs.copower_comp]
  cop_ext h := by
    simpa only [ctxComp, Equiv.apply_eq_iff_eq, decode_comp, Equiv.apply_symm_apply,
      Proofs.copower_comp] using h

end Silmaril.SSA.StrongIndexed.Closed
