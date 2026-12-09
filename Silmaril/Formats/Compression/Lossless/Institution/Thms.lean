module

public import Silmaril.Formats.Compression.Lossless.Institution.Defs
public import Silmaril.Formats.Compression.Lossless.Per.Defs
public import Silmaril.Logic.Institution

/-! # The institution of named lawful families: theorems

- **Satisfaction condition.** `sat_map_iff` states `M ⊨ σ(φ) ↔ M|σ ⊨ φ`:
  forward sentence translation and model restriction agree. The null-name
  variant is `nullSat_map_iff`.
- **Functoriality.** Translation is functorial (`Sen.map_id`, `Sen.map_comp`),
  giving the institutions `inst α : Sig ⥤ Room` and `nullInst`, their classic
  forms, and the semantic entailment systems. Translation carries entailment
  forward (`entails_map`).
- **Equations and the byte PER.** An equation between two terms at the same
  name is that code's `SamePlain` relation. Within a model, equations are
  symmetric and transitive.
- **Null name.** Two null terms agree exactly on equal bytes. A named term
  agrees with a null term exactly when its code decodes to those bytes. -/

@[expose] public section

namespace Silmaril.Formats.Compression.Lossless.Inst

open CategoryTheory
open Silmaril.Logic.Institution Silmaril.Logic.Institution.Metatheory Silmaril.Logic.Institution.Room

variable {α : Type}

/-- **Satisfaction condition**: forward translation agrees with model restriction. -/
theorem sat_map_iff {A B : Sig} (σ : A ⟶ B) (M : Model α B) (φ : Sen A) :
    Sat M (Sen.map σ φ) ↔ Sat (M.reduct σ) φ := Iff.rfl

/-- Translation along the identity. -/
theorem Sen.map_id {A : Sig} (φ : Sen A) : Sen.map (𝟙 A) φ = φ := rfl

/-- Translation along a composite. -/
theorem Sen.map_comp {A B C : Sig} (σ : A ⟶ B) (τ : B ⟶ C) (φ : Sen A) :
    Sen.map (σ ≫ τ) φ = Sen.map τ (Sen.map σ φ) := rfl

/-- The room of a signature: equations, named lawful families (discrete), satisfaction. -/
def room (α : Type) (A : Sig) : Room.{0, 1, 1} :=
  ⟨Sen A, Cat.of (Discrete (Model α A)), fun M φ => Sat (Discrete.as M) φ⟩

/-- The corridor of a renaming: translate sentences forward, restrict models backward. -/
def corridor (α : Type) {A B : Sig} (σ : A ⟶ B) : room α A ⟶ room α B :=
  ⟨Sen.map σ, Discrete.functor fun (M : Model α B) => Discrete.mk (M.reduct σ),
    fun M φ => sat_map_iff σ (Discrete.as M) φ⟩

/-- **The institution of named lawful families** with plaintexts in `α`. -/
def inst (α : Type) : Sig ⥤ Room.{0, 1, 1} where
  obj := room α
  map := corridor α
  map_id _ := Room.hom_ext rfl
    (CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ =>
      @Subsingleton.elim _ (Discrete.instSubsingletonDiscreteHom _ _) _ _))
  map_comp _ _ := Room.hom_ext rfl
    (CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ =>
      @Subsingleton.elim _ (Discrete.instSubsingletonDiscreteHom _ _) _ _))

/-- The institution in classic (Goguen–Burstall) form. -/
def classic (α : Type) : ClassicInstitution Sig := ClassicInstitution.ofRoomFunctor (inst α)

/-- The semantic entailment system. -/
def entailmentSys (α : Type) : Sig ⥤ ER.{0} := inst α ⋙ Room.semanticFunctor

/-- Translation carries entailment forward. -/
theorem entails_map {A B : Sig} (σ : A ⟶ B) {Γ : Set (Sen A)} {φ : Sen A}
    (h : (room α A).Entails Γ φ) : (room α B).Entails ((corridor α σ).sen '' Γ) ((corridor α σ).sen φ) :=
  (corridor α σ).entails_map h

/-- An equation at one name is that code's byte PER. -/
theorem sat_same_name_iff {A : Sig} (M : Model α A) (n : A.Name) (b c : Bytes) :
    Sat M (⟨n, b⟩, ⟨n, c⟩) ↔ (M.code n).rel.SamePlain b c := Iff.rfl

/-- Equations are symmetric. -/
theorem sat_symm {A : Sig} {M : Model α A} {t u : Term A.Name} (h : Sat M (t, u)) : Sat M (u, t) := by
  obtain ⟨x, ht, hu⟩ := h; exact ⟨x, hu, ht⟩

/-- Equations are transitive, through the middle term's lawful code. -/
theorem sat_trans {A : Sig} {M : Model α A} {t u v : Term A.Name} (h : Sat M (t, u)) (h' : Sat M (u, v)) :
    Sat M (t, v) := by
  obtain ⟨x, ht, hu⟩ := h; obtain ⟨y, hu', hv⟩ := h'; exact ⟨x, ht, (M.code u.name).lawful hu' hu ▸ hv⟩

/-! ### Null name -/

/-- Restricting a family commutes with adding the null name. -/
theorem withNull_reduct {A B : Sig} (σ : A ⟶ B) (M : Model Bytes B) (n : Option A.Name) :
    withNull (M.reduct σ).code n = withNull M.code (Option.map σ.rename n) := by
  cases n <;> rfl

/-- **Satisfaction condition** with the null name. -/
theorem nullSat_map_iff {A B : Sig} (σ : A ⟶ B) (M : Model Bytes B) (φ : NullSen A) :
    NullSat M (NullSen.map σ φ) ↔ NullSat (M.reduct σ) φ := by
  unfold NullSat Agree NullSen.map Term.map
  simp only [withNull_reduct]

/-- Null translation along the identity. -/
theorem NullSen.map_id {A : Sig} (φ : NullSen A) : NullSen.map (𝟙 A) φ = φ := by
  obtain ⟨⟨n, b⟩, ⟨m, c⟩⟩ := φ
  cases n <;> cases m <;> rfl

/-- Null translation along a composite. -/
theorem NullSen.map_comp {A B C : Sig} (σ : A ⟶ B) (τ : B ⟶ C) (φ : NullSen A) :
    NullSen.map (σ ≫ τ) φ = NullSen.map τ (NullSen.map σ φ) := by
  obtain ⟨⟨n, b⟩, ⟨m, c⟩⟩ := φ
  cases n <;> cases m <;> rfl

/-- The room with the null name. -/
def nullRoom (A : Sig) : Room.{0, 1, 1} :=
  ⟨NullSen A, Cat.of (Discrete (Model Bytes A)), fun M φ => NullSat (Discrete.as M) φ⟩

/-- The corridor with the null name. -/
def nullCorridor {A B : Sig} (σ : A ⟶ B) : nullRoom A ⟶ nullRoom B :=
  ⟨NullSen.map σ, Discrete.functor fun (M : Model Bytes B) => Discrete.mk (M.reduct σ),
    fun M φ => nullSat_map_iff σ (Discrete.as M) φ⟩

/-- **The byte institution with a null name** read as the literal identity. -/
def nullInst : Sig ⥤ Room.{0, 1, 1} where
  obj := nullRoom
  map := nullCorridor
  map_id _ := Room.hom_ext (funext NullSen.map_id)
    (CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ =>
      @Subsingleton.elim _ (Discrete.instSubsingletonDiscreteHom _ _) _ _))
  map_comp σ τ := Room.hom_ext (funext fun φ => NullSen.map_comp σ τ φ)
    (CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ =>
      @Subsingleton.elim _ (Discrete.instSubsingletonDiscreteHom _ _) _ _))

/-- Two null terms agree exactly on equal bytes. -/
theorem nullSat_null_iff {A : Sig} (M : Model Bytes A) (b c : Bytes) :
    NullSat M (⟨none, b⟩, ⟨none, c⟩) ↔ b = c :=
  ⟨fun ⟨_, hb, hc⟩ => hb.symm.trans hc, fun h => ⟨b, rfl, h⟩⟩

/-- A named term agrees with a null term exactly when its code decodes to those bytes. -/
theorem nullSat_literal_iff {A : Sig} (M : Model Bytes A) (n : A.Name) (b c : Bytes) :
    NullSat M (⟨some n, b⟩, ⟨none, c⟩) ↔ (M.code n).rel b c :=
  ⟨fun ⟨_, hb, (hc : _ = c)⟩ => hc ▸ hb, fun h => ⟨c, h, rfl⟩⟩

end Silmaril.Formats.Compression.Lossless.Inst
