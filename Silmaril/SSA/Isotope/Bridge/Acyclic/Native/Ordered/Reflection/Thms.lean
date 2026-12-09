module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.Reflection.Defs
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.Native.Ordered.Reflection

/-! # The reflected LetCase bridge for all ordered region models

**Posetal reflection** of a preordered algebra (`PreorderedAlgebra.reflection`):
- `PreorderedAlgebra.cls_le_iff`: the quotient map preserves **and reflects**
  `≤`;
- `PreorderedAlgebra.cls_op_eq`: it commutes with every operation (each
  operation is descended through representatives, which are mutually `≤`
  with the original arguments), so it is an algebra homomorphism
  (`PreorderedAlgebra.reflect`);
- `eval_reflection`: evaluation commutes with the quotient;
  `holds_reflection_iff`: a typed inequation holds in the reflection exactly
  when it holds in the preorder;
- `reflection_reduct`: the reflection commutes with signature reducts.

**For every ordered region model** `K` (no antisymmetry):
- `K.reflectedAlgebra` is the reflection of the categorical LetCase arrow
  algebra under the model's hom preorder; `reflectedAlgebra_reduct`:
  naturality under every signature map, in particular label reindexings;
- **`exit_holds_reflected`**: a written finite-exit sentence holds natively
  exactly when its packed LetCase sentence holds in `K.reflectedAlgebra`;
  `reified_holds_reflected` is the same for reified LetCase sentences;
- `PosetalModel.reflected_holds_iff_arrow`: compatibility with the posetal
  API. When the preorder is antisymmetric, the reflected and the arrow
  algebra satisfy the same inequations.

**Institutions** (over `InstrSig τ ε`, models: all ordered region models):
- `reflectedInst` / `reflectedInstitution`: LetCase refinement sentences
  satisfied in reflected arrow algebras;
- **`exitReflectedComorphism`**: written finite-exit inequalities to it, with
  the packed LetCase sentence and identity on models. Naturality is the
  syntactic square `packedPair_map`;
- `forgetReflectedComorphism`: the forgetful comparison from the existing
  LetCase refinement institution;
- `reflectedRealizedComorphism`: to the posetal realized institution,
  restricting models. `exitReflected_realized`: written exits through it are
  `exitRealizedCorridor`.

**Scoped regression**: the indiscrete re-ordering of any model collapses
every reflected carrier (`indiscrete_reflected_subsingleton`) and satisfies
every LetCase inequation there. It is not antisymmetric as soon as a hom-set
has two arrows (`indiscrete_not_antisymm`).

This is the reflection of each model's own arrow algebra, not a realization
of arbitrary LetCase ordered algebras. Single-fixed-`J` reflection is not
addressed.
-/

public section

namespace Silmaril.Isotope.Institution.Acyclic.Native.Ordered

open CategoryTheory CategoryTheory.Limits
open Silmaril.Logic.Institution (Inst Room)

universe u v w u' v'

namespace PreorderedAlgebra

variable {I : Type u} {Sig : Logic.Metatheory.TheoryModel.Signature.{u, v} I}

/-- **The quotient map preserves and reflects `≤`.** -/
theorem cls_le_iff (A : PreorderedAlgebra.{u, v, w} Sig) {i : I} (x y : A.toAlgebra.Carrier i) :
    (A.reflection.order i).le (A.cls x) (A.cls y) ↔ (A.ord i).le x y :=
  Iff.rfl

/-- **The quotient map commutes with every operation.** -/
theorem cls_op_eq (A : PreorderedAlgebra.{u, v, w} Sig) {i : I} (o : Sig.Op i)
    (a : (j : Fin (Sig.arity o)) → A.toAlgebra.Carrier (Sig.argSort o j)) :
    A.cls (A.toAlgebra.op o a) = A.reflection.op o (fun j => A.cls (a j)) :=
  cls_op A o a

/-- The quotient map, as an algebra homomorphism. -/
@[expose] noncomputable def reflect (A : PreorderedAlgebra.{u, v, w} Sig) :
    A.toAlgebra ⟶ A.reflection.toAlgebra where
  map x := A.cls x
  comm o a := cls_op_eq A o a

/-- **The posetal reflection commutes with signature reducts.** -/
theorem reflection_reduct' {J' : Type u'} {T : Logic.Metatheory.TheoryModel.Signature.{u', v'} J'}
    (f : Logic.Metatheory.TheoryModel.Signature.Hom Sig T) (A : PreorderedAlgebra.{u', v', w} T) :
    (A.reduct f).reflection = Logic.Metatheory.TheoryModel.OrderedAlgebra.reductObj f A.reflection :=
  reflection_reduct f A

end PreorderedAlgebra

/-- **Evaluation commutes with the quotient.** -/
theorem eval_reflection (Pr : Refinement.PSig.{u, v, w}) (A : PreorderedAlgebra.{u, v, w} Pr.sig)
    {i : Pr.Index} (a : Pr.syn.Carrier i) :
    Refinement.PSig.eval Pr A.reflection.toAlgebra a = A.cls (Refinement.PSig.eval Pr A.toAlgebra a) := by
  have h : Pr.isInitial.to A.reflection.toAlgebra = Pr.isInitial.to A.toAlgebra ≫ A.reflect :=
    Pr.isInitial.hom_ext _ _
  change (Pr.isInitial.to _).map a = _
  rw [h]
  rfl

/-- A typed inequation holds in the reflection exactly when it holds in the preorder. -/
theorem holds_reflection_iff (Pr : Refinement.PSig.{u, v, w}) (A : PreorderedAlgebra.{u, v, w} Pr.sig)
    (φ : Refinement.Pair Pr) :
    Refinement.Pair.Holds A.reflection φ ↔
      (A.ord _).le (Refinement.PSig.eval Pr A.toAlgebra φ.2.1) (Refinement.PSig.eval Pr A.toAlgebra φ.2.2) := by
  show (A.reflection.order _).le (Refinement.PSig.eval Pr A.reflection.toAlgebra φ.2.1)
    (Refinement.PSig.eval Pr A.reflection.toAlgebra φ.2.2) ↔ _
  rw [eval_reflection, eval_reflection]
  rfl

section Models

variable {τ ε : Type} [TypeFormers τ] {P Q S : InstrSig τ ε}
  {V C : Type 1} [Category.{0} V] [Category.{0} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  [Iteration C] [ElgotCategory C] {J : V ⥤ C} [StrongElgotFreydCategory J]

local notation "Γ₀" => (Ctx.nil : Ctx Empty τ)

theorem OrderedRegionModel.preorderedAlgebra_reduct (g : P ⟶ Q) (K : OrderedRegionModel J Q) :
    (K.reduct g).preorderedAlgebra = K.preorderedAlgebra.reduct (casePres.map g) :=
  PreorderedAlgebra.ext (CoherentRegionModel.caseAlgebra_reduct g K.model) HEq.rfl

/-- **Naturality of the reflected arrow algebra under signature maps.** -/
theorem OrderedRegionModel.reflectedAlgebra_reduct (g : P ⟶ Q) (K : OrderedRegionModel J Q) :
    (K.reduct g).reflectedAlgebra =
      (Logic.Metatheory.TheoryModel.OrderedAlgebra.reduct (casePres.map g)).obj K.reflectedAlgebra := by
  show (K.reduct g).preorderedAlgebra.reflection = _
  rw [OrderedRegionModel.preorderedAlgebra_reduct]
  exact PreorderedAlgebra.reflection_reduct' _ _

theorem OrderedRegionModel.reflected_holds_iff (K : OrderedRegionModel J P)
    (φ : Refinement.Pair (Refinement.casePSig P.Instr Γ₀)) :
    Refinement.Pair.Holds K.reflectedAlgebra φ ↔
      (K.order.ord _ _).le (Refinement.PSig.eval _ K.model.caseAlgebra φ.2.1)
        (Refinement.PSig.eval _ K.model.caseAlgebra φ.2.2) :=
  holds_reflection_iff _ K.preorderedAlgebra φ

/-- **Compatibility with the posetal API.** -/
theorem PosetalModel.reflected_holds_iff_arrow (M : PosetalModel J P)
    (φ : Refinement.Pair (Refinement.casePSig P.Instr Γ₀)) :
    Refinement.Pair.Holds M.model.reflectedAlgebra φ ↔ Refinement.Pair.Holds M.arrowAlgebra φ :=
  M.model.reflected_holds_iff φ

/-- **The indiscrete re-ordering collapses every reflected carrier.** -/
theorem indiscrete_reflected_subsingleton (K : OrderedRegionModel J P) (i : Theory.TypingIndex τ) :
    Subsingleton (K.indiscrete.reflectedAlgebra.Carrier i) :=
  ⟨fun x y => Quotient.inductionOn₂ x y fun _ _ => Quotient.sound ⟨trivial, trivial⟩⟩

/-- Every LetCase inequation holds in the reflected indiscrete arrow algebra. -/
theorem indiscrete_holds (K : OrderedRegionModel J P) (φ : Refinement.Pair (Refinement.casePSig P.Instr Γ₀)) :
    Refinement.Pair.Holds K.indiscrete.reflectedAlgebra φ :=
  (K.indiscrete.reflected_holds_iff φ).mpr trivial

omit [SymmetricPremonoidalCategory C] [DistributivePremonoidalCategory C] [ElgotCategory C] in
/-- The indiscrete hom preorder is not antisymmetric as soon as a hom-set has
two distinct arrows. -/
theorem indiscrete_not_antisymm {X Y : C} {f g : X ⟶ Y} (hfg : f ≠ g) :
    ¬ (∀ (h k : X ⟶ Y), (indiscreteOrder.ord X Y).le h k → (indiscreteOrder.ord X Y).le k h → h = k) :=
  fun anti => hfg (anti f g trivial trivial)

/-! ## Institutions -/

/-- LetCase refinement sentences, satisfied in the reflected arrow algebras of
all ordered region models. -/
@[expose] noncomputable def reflectedRoom (J : V ⥤ C) [StrongElgotFreydCategory J] (P : InstrSig τ ε) :
    Room.{0, 0, 1} where
  Sen := Refinement.Sentence (Refinement.casePSig P.Instr Γ₀)
  Mod := orderedRegionModelCategory J P
  Sat K s := Refinement.Sentence.Holds (ShrinkHoms.fromShrinkHoms K).as.reflectedAlgebra s

instance reflectedDiscrete (P : InstrSig τ ε) : IsDiscrete (reflectedRoom J P).Mod where
  subsingleton _ _ :=
    (ShrinkHoms.inverse.{0} (Discrete (OrderedRegionModel J P))).map_injective.subsingleton
  eq_of_hom f :=
    congrArg (ShrinkHoms.toShrinkHoms ∘ Discrete.mk)
      (Discrete.eq_of_hom ((ShrinkHoms.inverse.{0} (Discrete (OrderedRegionModel J P))).map f))

/-- Ordered region models to their reflected arrow algebras. -/
@[expose] noncomputable def reflectedFunctor (P : InstrSig τ ε) :
    (reflectedRoom J P).Mod ⥤ (Refinement.room (casePres.obj P)).Mod :=
  ShrinkHoms.inverse.{0} (Discrete (OrderedRegionModel J P)) ⋙
    Discrete.functor (fun K => K.reflectedAlgebra)

/-- Relabelling: the LetCase sentence map and the existing model reduct. -/
@[expose] noncomputable def reflectedCorridor (g : P ⟶ Q) : reflectedRoom J P ⟶ reflectedRoom J Q where
  sen := Refinement.Sentence.map (casePres.map g)
  mod := regionReductFunctor g
  sat K s := (Refinement.Sentence.holds_map (casePres.map g) _ s).trans (by
    show Refinement.Sentence.Holds ((Logic.Metatheory.TheoryModel.OrderedAlgebra.reduct (casePres.map g)).obj
        (ShrinkHoms.fromShrinkHoms K).as.reflectedAlgebra) s ↔
      Refinement.Sentence.Holds ((ShrinkHoms.fromShrinkHoms K).as.reduct g).reflectedAlgebra s
    rw [OrderedRegionModel.reflectedAlgebra_reduct]
    exact Iff.rfl)

theorem reflectedCorridor_id (P : InstrSig τ ε) : reflectedCorridor (J := J) (𝟙 P) = 𝟙 (reflectedRoom J P) :=
  Room.hom_ext (funext fun s => by
      show Refinement.Sentence.map (casePres.map (𝟙 P)) s = s
      rw [casePres.map_id]
      exact Refinement.Sentence.map_id s)
    (by
      have h := congrArg Silmaril.Logic.Institution.Corridor.mod (regionCorridor_id (J := J) P)
      exact h)

theorem reflectedCorridor_comp (f : P ⟶ Q) (g : Q ⟶ S) :
    reflectedCorridor (J := J) (f ≫ g) = reflectedCorridor f ≫ reflectedCorridor g :=
  Room.hom_ext (funext fun s => by
      show Refinement.Sentence.map (casePres.map (f ≫ g)) s = _
      rw [casePres.map_comp]
      exact Refinement.Sentence.map_comp _ _ s)
    (by
      have h := congrArg Silmaril.Logic.Institution.Corridor.mod (regionCorridor_comp (J := J) f g)
      exact h)

/-- **The reflected LetCase institution over all ordered region models.** -/
@[expose] noncomputable def reflectedInst (J : V ⥤ C) [StrongElgotFreydCategory J] :
    InstrSig τ ε ⥤ Room.{0, 0, 1} where
  obj := reflectedRoom J
  map g := reflectedCorridor g
  map_id := reflectedCorridor_id
  map_comp := reflectedCorridor_comp

@[expose] noncomputable def reflectedInstitution (J : V ⥤ C) [StrongElgotFreydCategory J] (τ ε : Type)
    [TypeFormers τ] : Inst.{1, 0, 0, 0, 1} :=
  ⟨InstrSig τ ε, reflectedInst J⟩

/-- The forgetful comparison from the LetCase refinement institution. -/
@[expose] noncomputable def forgetReflectedCorridor (P : InstrSig τ ε) :
    Refinement.room (casePres.obj P) ⟶ reflectedRoom J P where
  sen := id
  mod := reflectedFunctor P
  sat _ _ := Iff.rfl

theorem forgetReflectedCorridor_natural (g : P ⟶ Q) :
    Refinement.corridor (casePres.map g) ≫ forgetReflectedCorridor (J := J) Q =
      forgetReflectedCorridor P ≫ reflectedCorridor g :=
  Room.hom_ext rfl (reflected_discrete_functor_ext fun K =>
    (OrderedRegionModel.reflectedAlgebra_reduct g (ShrinkHoms.fromShrinkHoms K).as).symm)

@[expose] noncomputable def forgetReflectedComorphism (τ ε : Type) [TypeFormers τ] :
    Inst.CoHom (letCaseRefinementInstitution τ ε) (reflectedInstitution J τ ε) where
  Φ := 𝟭 _
  ρ := { app := forgetReflectedCorridor, naturality := fun _ _ g => forgetReflectedCorridor_natural g }

/-- Restrict to posetal models: identical sentences, compatible satisfaction. -/
@[expose] noncomputable def reflectedRealizedCorridor (P : InstrSig τ ε) :
    reflectedRoom J P ⟶ realizedRoom J P where
  sen := id
  mod := forgetPosetal P
  sat M s := by
    show Refinement.Sentence.Holds (ShrinkHoms.fromShrinkHoms M).as.arrowAlgebra s ↔
      Refinement.Sentence.Holds (ShrinkHoms.fromShrinkHoms M).as.model.reflectedAlgebra s
    exact forall₂_congr fun φ _ => ((ShrinkHoms.fromShrinkHoms M).as.reflected_holds_iff_arrow φ).symm

theorem reflectedRealizedCorridor_natural (g : P ⟶ Q) :
    reflectedCorridor (J := J) g ≫ reflectedRealizedCorridor Q =
      reflectedRealizedCorridor P ≫ realizedCorridor g :=
  Room.hom_ext rfl (reflected_discrete_functor_ext fun _ => rfl)

/-- **The reflected institution maps to the posetal realized one** (restriction). -/
@[expose] noncomputable def reflectedRealizedComorphism (τ ε : Type) [TypeFormers τ] :
    Inst.CoHom (reflectedInstitution J τ ε) (realizedInstitution J τ ε) where
  Φ := 𝟭 _
  ρ := { app := reflectedRealizedCorridor, naturality := fun _ _ g => reflectedRealizedCorridor_natural g }

variable [FreydCategory.CentralUnit J]

/-- **Exact model-wise satisfaction in every ordered region model.** -/
theorem exit_holds_reflected (K : OrderedRegionModel J P) (e : ExitInequality P) :
    RegionLe J K (nativeSentence e) ↔ Refinement.Pair.Holds K.reflectedAlgebra (packedPair e) :=
  (K.exit_le_eval_iff e).trans (K.reflected_holds_iff _).symm

theorem reified_holds_reflected (K : OrderedRegionModel J P)
    (φ : Refinement.Pair (Refinement.casePSig P.Instr Γ₀)) :
    RegionLe J K (reifiedSentence φ) ↔ Refinement.Pair.Holds K.reflectedAlgebra φ :=
  (K.reified_le_eval_iff φ).trans (K.reflected_holds_iff φ).symm

/-- Written finite-exit inequalities to reflected LetCase models. -/
@[expose] noncomputable def exitReflectedCorridor (P : InstrSig τ ε) :
    orderedExitRoom J P ⟶ reflectedRoom J P where
  sen e := [packedPair e]
  mod := 𝟭 _
  sat K e := List.forall_mem_singleton.trans (exit_holds_reflected (ShrinkHoms.fromShrinkHoms K).as e).symm

theorem exitReflectedCorridor_natural (g : P ⟶ Q) :
    exitCorridor (J := J) g ≫ exitReflectedCorridor Q = exitReflectedCorridor P ≫ reflectedCorridor g :=
  Room.hom_ext (funext fun e => congrArg (fun φ => [φ]) (packedPair_map g e))
    (reflected_discrete_functor_ext fun _ => rfl)

/-- **The bundled comorphism from written finite-exit inequalities to the
reflected LetCase institution over all ordered region models.** -/
@[expose] noncomputable def exitReflectedComorphism (τ ε : Type) [TypeFormers τ] :
    Inst.CoHom (orderedExitInstitution J τ ε) (reflectedInstitution J τ ε) where
  Φ := 𝟭 _
  ρ := { app := exitReflectedCorridor, naturality := fun _ _ g => exitReflectedCorridor_natural g }

/-- **Compatibility**: written exits through the reflected institution and the
restriction to posetal models give the posetal written-exit corridor. -/
theorem exitReflected_realized (P : InstrSig τ ε) :
    exitReflectedCorridor (J := J) P ≫ reflectedRealizedCorridor P = exitRealizedCorridor P :=
  Room.hom_ext rfl rfl

end Models

end Silmaril.Isotope.Institution.Acyclic.Native.Ordered
