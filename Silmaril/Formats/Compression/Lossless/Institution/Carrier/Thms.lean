module

public import Silmaril.Formats.Compression.Lossless.Institution.Carrier.Defs
public import Silmaril.Formats.Compression.Lossless.Analysis.Aggregate.Thms
public import Silmaril.Logic.Institution
import Silmaril.Proofs.Formats.Compression.Lossless.Institution.Carrier

/-! # The measured-carrier institution: theorems

- **Satisfaction condition** (`psat_map_iff`, `tsat_map_iff`). Pushing the
  law forward along a measure-preserving map and restricting the encoder agree.
  This is the weighted-map law `below_map_iff` combined with measure
  preservation.
- **Functoriality.** Translation is functorial, giving `pInst` and `tInst`
  (partial and total encoders) as functors `MSig ⥤ Room`, with classic forms
  and forward entailment translation.
- **Total vs partial.** A total model satisfies a sentence exactly when its
  partial view does, and the view commutes with restriction.
- **Guards.** A zero threshold denominator never gives a sentence.
- **Partial semantics.** `PSat` needs every positive-weight entry encodable. The
  domain-conditioned `PSatOnDomain` drops failures first. The two agree for
  covering encoders and for total ones. -/

@[expose] public section

namespace Silmaril.Formats.Compression.Lossless.CarrierInst

open CategoryTheory
open Silmaril.Logic.Institution Silmaril.Logic.Institution.Room
open Silmaril.Formats.Compression.Lossless.Analysis

/-- **Satisfaction condition** for partial encoders. -/
theorem psat_map_iff {A B : MSig} (f : A ⟶ B) (M : PModel B) (φ : Sen A) :
    PSat M (Sen.map f φ) ↔ PSat (M.reduct f) φ :=
  Proofs.Formats.Compression.Lossless.Institution.Carrier.psat_map_iff f M φ

/-- The partial view commutes with restriction. -/
theorem toPModel_reduct {A B : MSig} (f : A ⟶ B) (T : TModel B) : (T.reduct f).toPModel = T.toPModel.reduct f :=
  rfl

/-- **Satisfaction condition** for total encoders. -/
theorem tsat_map_iff {A B : MSig} (f : A ⟶ B) (T : TModel B) (φ : Sen A) :
    TSat T (Sen.map f φ) ↔ TSat (T.reduct f) φ :=
  psat_map_iff f T.toPModel φ

/-- Translation along the identity. -/
theorem Sen.map_id {A : MSig} (φ : Sen A) : Sen.map (𝟙 A) φ = φ := Proofs.Formats.Compression.Lossless.Institution.Carrier.Sen.map_id φ

/-- Translation along a composite. -/
theorem Sen.map_comp {A B C : MSig} (f : A ⟶ B) (g : B ⟶ C) (φ : Sen A) :
    Sen.map (f ≫ g) φ = Sen.map g (Sen.map f φ) := Proofs.Formats.Compression.Lossless.Institution.Carrier.Sen.map_comp f g φ

/-- The room of a measured carrier, partial encoders. -/
def pRoom (A : MSig) : Room.{0, 1, 1} :=
  ⟨Sen A, Cat.of (Discrete (PModel A)), fun M φ => PSat (Discrete.as M) φ⟩

/-- The room of a measured carrier, total encoders. -/
def tRoom (A : MSig) : Room.{0, 1, 1} :=
  ⟨Sen A, Cat.of (Discrete (TModel A)), fun T φ => TSat (Discrete.as T) φ⟩

/-- The corridor of a measure-preserving map, partial encoders. -/
def pCorridor {A B : MSig} (f : A ⟶ B) : pRoom A ⟶ pRoom B :=
  ⟨Sen.map f, Discrete.functor fun (M : PModel B) => Discrete.mk (M.reduct f),
    fun M φ => psat_map_iff f (Discrete.as M) φ⟩

/-- The corridor of a measure-preserving map, total encoders. -/
def tCorridor {A B : MSig} (f : A ⟶ B) : tRoom A ⟶ tRoom B :=
  ⟨Sen.map f, Discrete.functor fun (T : TModel B) => Discrete.mk (T.reduct f),
    fun T φ => tsat_map_iff f (Discrete.as T) φ⟩

/-- **The measured-carrier institution**, partial encoders. -/
def pInst : MSig ⥤ Room.{0, 1, 1} where
  obj := pRoom
  map := pCorridor
  map_id _ := Room.hom_ext (funext Sen.map_id)
    (CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ =>
      @Subsingleton.elim _ (Discrete.instSubsingletonDiscreteHom _ _) _ _))
  map_comp f g := Room.hom_ext (funext fun φ => Sen.map_comp f g φ)
    (CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ =>
      @Subsingleton.elim _ (Discrete.instSubsingletonDiscreteHom _ _) _ _))

/-- **The measured-carrier institution**, total encoders. -/
def tInst : MSig ⥤ Room.{0, 1, 1} where
  obj := tRoom
  map := tCorridor
  map_id _ := Room.hom_ext (funext Sen.map_id)
    (CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ =>
      @Subsingleton.elim _ (Discrete.instSubsingletonDiscreteHom _ _) _ _))
  map_comp f g := Room.hom_ext (funext fun φ => Sen.map_comp f g φ)
    (CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ =>
      @Subsingleton.elim _ (Discrete.instSubsingletonDiscreteHom _ _) _ _))

/-- Classic form, partial encoders. -/
def pClassic : ClassicInstitution MSig := ClassicInstitution.ofRoomFunctor pInst

/-- Classic form, total encoders. -/
def tClassic : ClassicInstitution MSig := ClassicInstitution.ofRoomFunctor tInst

/-- Translation carries entailment forward. -/
theorem entails_map {A B : MSig} (f : A ⟶ B) {Γ : Set (Sen A)} {φ : Sen A}
    (h : (pRoom A).Entails Γ φ) : (pRoom B).Entails ((pCorridor f).sen '' Γ) ((pCorridor f).sen φ) :=
  (pCorridor f).entails_map h

/-- A total model satisfies a sentence exactly when its partial view does. -/
theorem tsat_iff_psat {A : MSig} (T : TModel A) (φ : Sen A) : TSat T φ ↔ PSat T.toPModel φ := Iff.rfl

/-- A zero threshold denominator never gives a sentence. -/
theorem psat_q_zero {A : MSig} (M : PModel A) (P : Law A.Carrier) (p : Nat) : ¬ PSat M (P, p, 0) :=
  q_zero_not_below _ _ _ _

/-- The `< 1` sentence: coverage, a positive weighted size, and a strictly smaller weighted length. -/
theorem psat_compresses_iff {A : MSig} (M : PModel A) (P : Law A.Carrier) :
    PSat M (compresses P) ↔
      Covers M.enc P ∧ 0 < weightedSize A.size P ∧ weightedEncoded M.enc P < weightedSize A.size P :=
  Proofs.Formats.Compression.Lossless.Institution.Carrier.psat_compresses_iff M P

/-- The domain-conditioned law is always covered. -/
theorem covers_domainLaw {A : MSig} (enc : A.Carrier → Option Bytes) (P : Law A.Carrier) :
    Covers enc (domainLaw enc P) :=
  Proofs.Formats.Compression.Lossless.Institution.Carrier.covers_domainLaw enc P

/-- For a covering encoder, domain-conditioned satisfaction is ordinary satisfaction. -/
theorem psatOnDomain_iff_of_covers {A : MSig} (M : PModel A) {P : Law A.Carrier} (cov : Covers M.enc P)
    (p q : Nat) : PSatOnDomain M (P, p, q) ↔ PSat M (P, p, q) :=
  Proofs.Formats.Compression.Lossless.Institution.Carrier.psatOnDomain_iff_of_covers M cov p q

/-- For a total encoder, domain-conditioned satisfaction is total satisfaction. -/
theorem psatOnDomain_total_iff {A : MSig} (T : TModel A) (φ : Sen A) : PSatOnDomain T.toPModel φ ↔ TSat T φ :=
  Proofs.Formats.Compression.Lossless.Institution.Carrier.psatOnDomain_total_iff T φ

end Silmaril.Formats.Compression.Lossless.CarrierInst
