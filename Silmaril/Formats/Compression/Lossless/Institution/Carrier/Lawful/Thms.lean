module

public import Silmaril.Formats.Compression.Lossless.Institution.Carrier.Lawful.Defs
public import Silmaril.Formats.Compression.Lossless.Institution.Carrier.Thms

/-! # The lossless measured-carrier institution: theorems

- **Satisfaction condition** (`lsat_map_iff`, `ltsat_map_iff`). It is the
  observational condition `CarrierInst.psat_map_iff`, which is the weighted-map
  law plus measure preservation, applied to the encoders. The pulled-back codes
  do not enter satisfaction.
- **Institutions** `lInst` and `ltInst : ESig ⥤ Room`, with classic forms.
- **Agreement with the observational institution.** Forgetting the code commutes
  with reducts (`toPModel_reduct`), translation is the observational one along
  `forget` (`Sen.map_eq`), and satisfaction is preserved (`lsat_iff_psat`). So
  this institution is `CarrierInst.pInst` restricted to embeddings, with codes
  added.
- **Lossless.** In a model of a sentence, every positive-weight plaintext is
  encoded, and the lawful code decodes it back (`decodes_of_lsat`).
- `< 1`: `lsat_compresses_iff`. -/

@[expose] public section

namespace Silmaril.Formats.Compression.Lossless.CarrierInst.Lawful

open CategoryTheory
open Silmaril.Logic.Institution Silmaril.Logic.Institution.Room
open Silmaril.Formats.Compression.Lossless.Analysis

/-- Forgetting the code commutes with reducts. -/
theorem toPModel_reduct {A B : ESig} (f : A ⟶ B) (M : LModel B) : (M.reduct f).toPModel = M.toPModel.reduct f.toHom :=
  rfl

/-- Translation is the observational one along the forgetful functor. -/
theorem Sen.map_eq {A B : ESig} (f : A ⟶ B) (φ : Sen A) : Sen.map f φ = CarrierInst.Sen.map (forget.map f) φ := rfl

/-- Satisfaction is observational satisfaction of the forgotten model. -/
theorem lsat_iff_psat {A : ESig} (M : LModel A) (φ : Sen A) : LSat M φ ↔ PSat M.toPModel φ := Iff.rfl

/-- Total models satisfy exactly what their partial view satisfies. -/
theorem ltsat_iff_lsat {A : ESig} (T : LTModel A) (φ : Sen A) : LTSat T φ ↔ LSat T.toLModel φ := Iff.rfl

/-- **Satisfaction condition**, partial encoders: the weighted-map law. -/
theorem lsat_map_iff {A B : ESig} (f : A ⟶ B) (M : LModel B) (φ : Sen A) :
    LSat M (Sen.map f φ) ↔ LSat (M.reduct f) φ :=
  CarrierInst.psat_map_iff f.toHom M.toPModel φ

/-- **Satisfaction condition**, total encoders. -/
theorem ltsat_map_iff {A B : ESig} (f : A ⟶ B) (T : LTModel B) (φ : Sen A) :
    LTSat T (Sen.map f φ) ↔ LTSat (T.reduct f) φ :=
  CarrierInst.tsat_map_iff f.toHom T.toTModel φ

/-- Translation along the identity. -/
theorem Sen.map_id {A : ESig} (φ : Sen A) : Sen.map (𝟙 A) φ = φ := CarrierInst.Sen.map_id φ

/-- Translation along a composite. -/
theorem Sen.map_comp {A B C : ESig} (f : A ⟶ B) (g : B ⟶ C) (φ : Sen A) :
    Sen.map (f ≫ g) φ = Sen.map g (Sen.map f φ) := CarrierInst.Sen.map_comp f.toHom g.toHom φ

/-- The room, partial encoders. -/
def lRoom (A : ESig) : Room.{0, 1, 1} :=
  ⟨Sen A, Cat.of (Discrete (LModel A)), fun M φ => LSat (Discrete.as M) φ⟩

/-- The room, total encoders. -/
def ltRoom (A : ESig) : Room.{0, 1, 1} :=
  ⟨Sen A, Cat.of (Discrete (LTModel A)), fun T φ => LTSat (Discrete.as T) φ⟩

/-- The corridor of an embedding, partial encoders. -/
def lCorridor {A B : ESig} (f : A ⟶ B) : lRoom A ⟶ lRoom B :=
  ⟨Sen.map f, Discrete.functor fun (M : LModel B) => Discrete.mk (M.reduct f),
    fun M φ => lsat_map_iff f (Discrete.as M) φ⟩

/-- The corridor of an embedding, total encoders. -/
def ltCorridor {A B : ESig} (f : A ⟶ B) : ltRoom A ⟶ ltRoom B :=
  ⟨Sen.map f, Discrete.functor fun (T : LTModel B) => Discrete.mk (T.reduct f),
    fun T φ => ltsat_map_iff f (Discrete.as T) φ⟩

/-- **The lossless measured-carrier institution**, partial encoders. -/
def lInst : ESig ⥤ Room.{0, 1, 1} where
  obj := lRoom
  map := lCorridor
  map_id _ := Room.hom_ext (funext Sen.map_id)
    (CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ =>
      @Subsingleton.elim _ (Discrete.instSubsingletonDiscreteHom _ _) _ _))
  map_comp f g := Room.hom_ext (funext fun φ => Sen.map_comp f g φ)
    (CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ =>
      @Subsingleton.elim _ (Discrete.instSubsingletonDiscreteHom _ _) _ _))

/-- **The lossless measured-carrier institution**, total encoders. -/
def ltInst : ESig ⥤ Room.{0, 1, 1} where
  obj := ltRoom
  map := ltCorridor
  map_id _ := Room.hom_ext (funext Sen.map_id)
    (CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ =>
      @Subsingleton.elim _ (Discrete.instSubsingletonDiscreteHom _ _) _ _))
  map_comp f g := Room.hom_ext (funext fun φ => Sen.map_comp f g φ)
    (CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ =>
      @Subsingleton.elim _ (Discrete.instSubsingletonDiscreteHom _ _) _ _))

/-- Classic form, partial encoders. -/
def lClassic : ClassicInstitution ESig := ClassicInstitution.ofRoomFunctor lInst

/-- Classic form, total encoders. -/
def ltClassic : ClassicInstitution ESig := ClassicInstitution.ofRoomFunctor ltInst

/-- In a model of a sentence, positive-weight plaintexts are encoded and decode back. -/
theorem decodes_of_lsat {A : ESig} {M : LModel A} {φ : Sen A} (h : LSat M φ) :
    ∀ e ∈ φ.1, 0 < e.2 → ∃ stored, M.enc e.1 = some stored ∧ M.code.rel stored e.1 := by
  intro e he pos
  obtain ⟨stored, hs⟩ := Option.isSome_iff_exists.mp (h.1 e he pos)
  exact ⟨stored, hs, M.sound e.1 stored hs⟩

/-- The `< 1` sentence. -/
theorem lsat_compresses_iff {A : ESig} (M : LModel A) (P : Law A.sig.Carrier) :
    LSat M (compresses P) ↔
      Covers M.enc P ∧ 0 < weightedSize A.sig.size P ∧ weightedEncoded M.enc P < weightedSize A.sig.size P :=
  psat_compresses_iff M.toPModel P

end Silmaril.Formats.Compression.Lossless.CarrierInst.Lawful
