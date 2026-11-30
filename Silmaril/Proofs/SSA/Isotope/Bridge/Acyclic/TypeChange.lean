module

public import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.TypeChangeSyntax

public section

namespace Silmaril.Isotope.Institution.Acyclic

open CategoryTheory CategoryTheory.Limits
open Silmaril.Logic.Institution (Room)
open Morphism (SignatureMap)

section ModelPullback

universe u v w x y h k

variable {τ υ κ : Type u} {ε δ ξ : Type w} [TypeFormers τ] [TypeFormers υ] [TypeFormers κ]
  {P : InstrSig.WithUniverses.{u, v, w} τ ε} {Q : InstrSig.WithUniverses.{u, v, w} υ δ}
  {S : InstrSig.WithUniverses.{u, v, w} κ ξ}
  (g : SignatureMap P.Instr Q.Instr τ υ ε δ) [g.PreservesProducts] [g.PreservesSums]
  (h : SignatureMap Q.Instr S.Instr υ κ δ ξ) [h.PreservesProducts] [h.PreservesSums]

variable {V : Type x} {C : Type y} [Category.{h} V] [Category.{k} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  [Iteration C] [ElgotCategory C] {J : V ⥤ C} [StrongElgotFreydCategory J]

private theorem coherentModelFunctor_ext {D : Type*} [Category* D]
    {F G : D ⥤ coherentModelCategory J P} (he : ∀ K, F.obj K = G.obj K) : F = G := by
  refine CategoryTheory.Functor.ext he (fun _ _ _ => ?_)
  exact (ShrinkHoms.inverse.{0} (Discrete (CoherentRegionModel J P))).map_injective
    (Subsingleton.elim _ _)

theorem pullbackModels_id_proof (wid : ∀ K : CoherentRegionModel J P, RegionWitnessPullback
      (P := P) (Q := P) SignatureMap.id K) :
    pullbackModels (P := P) (Q := P) SignatureMap.id wid = 𝟭 (coherentModelCategory J P) := by
  apply coherentModelFunctor_ext
  intro K
  exact congrArg (ShrinkHoms.toShrinkHoms ∘ Discrete.mk) (K.fromShrinkHoms.as.pullback_id _)

theorem pullbackModels_comp_proof (wg : ∀ K : CoherentRegionModel J Q, RegionWitnessPullback g K)
    (wh : ∀ K : CoherentRegionModel J S, RegionWitnessPullback h K)
    (wgh : ∀ K : CoherentRegionModel J S, RegionWitnessPullback (h.comp g) K) :
    pullbackModels (h.comp g) wgh = pullbackModels h wh ⋙ pullbackModels g wg := by
  apply coherentModelFunctor_ext
  intro K
  exact congrArg (ShrinkHoms.toShrinkHoms ∘ Discrete.mk)
    (K.fromShrinkHoms.as.pullback_comp g h _ _ _)

end ModelPullback

variable {τ υ κ ε δ ξ : Type} [TypeFormers τ] [TypeFormers υ] [TypeFormers κ]
  {P : InstrSig τ ε} {Q : InstrSig υ δ} {S : InstrSig κ ξ}
  (g : SignatureMap P.Instr Q.Instr τ υ ε δ)
  (h : SignatureMap Q.Instr S.Instr υ κ δ ξ)
  [g.PreservesProducts] [g.PreservesSums] [h.PreservesProducts] [h.PreservesSums]
  {V C : Type 1} [Category.{0} V] [Category.{0} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  [Iteration C] [ElgotCategory C] {J : V ⥤ C} [StrongElgotFreydCategory J]
  [FreydCategory.CentralUnit J]

theorem ssaSignatureCorridor_id_proof :
    ssaSignatureCorridor (J := J) (P := P) (Q := P) SignatureMap.id = 𝟙 (ssaRoom J P) :=
  Room.hom_ext (funext mapSSASignature_id_proof) (pullbackModels_id_proof _)

theorem ssaSignatureCorridor_comp_proof :
    ssaSignatureCorridor (J := J) (h.comp g) = ssaSignatureCorridor g ≫ ssaSignatureCorridor h :=
  Room.hom_ext (funext (mapSSASignature_comp_proof g h)) (pullbackModels_comp_proof g h _ _ _)

theorem ssaSignatureCorridor_primitive_mod_proof {P Q : InstrSig τ ε} (f : P ⟶ Q) :
    (ssaSignatureCorridor (J := J) f.toSignatureMap).mod = (ssaCorridor (J := J) f).mod := by
  refine ssaModelFunctor_ext fun K => ?_
  exact congrArg (ShrinkHoms.toShrinkHoms ∘ Discrete.mk)
    (K.fromShrinkHoms.as.pullback_primitive f _)

end Silmaril.Isotope.Institution.Acyclic
