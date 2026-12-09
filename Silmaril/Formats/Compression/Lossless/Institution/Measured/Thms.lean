module

public import Silmaril.Formats.Compression.Lossless.Institution.Measured.Defs
public import Silmaril.Formats.Compression.Lossless.Institution.Thms
public import Silmaril.Formats.Compression.Lossless.Analysis.Aggregate.Thms

/-! # The measured compression institution: theorems

- **Satisfaction conditions.** `msat_map_iff` and `tsat_map_iff` hold by
  `Iff.rfl`. Translation is functorial, giving `mInst α` and `tInst α`, the
  partial and total institutions, with classic forms.
- **Total vs partial.** A total model satisfies a sentence exactly when its
  partial view does, and the view commutes with reducts.
- **Compression `< 1`.** `compresses n μ` holds exactly when the encoder covers
  the positive-weight entries, the weighted size is positive, and the weighted
  encoded length is strictly smaller.
- **Positive support.** Satisfaction depends only on the positive-weight part
  of the law.
- **Decoding.** In a model of `(n, μ, p, q)`, every positive-weight plaintext
  has an encoding, and the named lawful code decodes it back to that
  plaintext.
- **Zero denominator.** No sentence with threshold denominator `q = 0` holds
  (`msat_q_zero`, `tsat_q_zero`, and a regression). -/

@[expose] public section

namespace Silmaril.Formats.Compression.Lossless.Inst

open CategoryTheory
open Silmaril.Logic.Institution Silmaril.Logic.Institution.Room
open Silmaril.Formats.Compression.Lossless.Analysis

variable {α : Type}

/-- **Satisfaction condition** for partial encoders. -/
theorem msat_map_iff {A B : Sig} (σ : A ⟶ B) (M : MModel α B) (φ : MSen α A) :
    MSat M (MSen.map σ φ) ↔ MSat (M.reduct σ) φ := Iff.rfl

/-- **Satisfaction condition** for total encoders. -/
theorem tsat_map_iff {A B : Sig} (σ : A ⟶ B) (T : TModel α B) (φ : MSen α A) :
    TSat T (MSen.map σ φ) ↔ TSat (T.reduct σ) φ := Iff.rfl

/-- Translation along the identity. -/
theorem MSen.map_id {A : Sig} (φ : MSen α A) : MSen.map (𝟙 A) φ = φ := rfl

/-- Translation along a composite. -/
theorem MSen.map_comp {A B C : Sig} (σ : A ⟶ B) (τ : B ⟶ C) (φ : MSen α A) :
    MSen.map (σ ≫ τ) φ = MSen.map τ (MSen.map σ φ) := rfl

/-- The measured room with partial encoders. -/
def mRoom (α : Type) (A : Sig) : Room.{0, 1, 1} :=
  ⟨MSen α A, Cat.of (Discrete (MModel α A)), fun M φ => MSat (Discrete.as M) φ⟩

/-- The measured room with total encoders. -/
def tRoom (α : Type) (A : Sig) : Room.{0, 1, 1} :=
  ⟨MSen α A, Cat.of (Discrete (TModel α A)), fun T φ => TSat (Discrete.as T) φ⟩

/-- The corridor with partial encoders. -/
def mCorridor (α : Type) {A B : Sig} (σ : A ⟶ B) : mRoom α A ⟶ mRoom α B :=
  ⟨MSen.map σ, Discrete.functor fun (M : MModel α B) => Discrete.mk (M.reduct σ),
    fun M φ => msat_map_iff σ (Discrete.as M) φ⟩

/-- The corridor with total encoders. -/
def tCorridor (α : Type) {A B : Sig} (σ : A ⟶ B) : tRoom α A ⟶ tRoom α B :=
  ⟨MSen.map σ, Discrete.functor fun (T : TModel α B) => Discrete.mk (T.reduct σ),
    fun T φ => tsat_map_iff σ (Discrete.as T) φ⟩

/-- **The measured compression institution** with partial encoders. -/
def mInst (α : Type) : Sig ⥤ Room.{0, 1, 1} where
  obj := mRoom α
  map := mCorridor α
  map_id _ := Room.hom_ext rfl
    (CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ =>
      @Subsingleton.elim _ (Discrete.instSubsingletonDiscreteHom _ _) _ _))
  map_comp _ _ := Room.hom_ext rfl
    (CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ =>
      @Subsingleton.elim _ (Discrete.instSubsingletonDiscreteHom _ _) _ _))

/-- **The measured compression institution** with total encoders. -/
def tInst (α : Type) : Sig ⥤ Room.{0, 1, 1} where
  obj := tRoom α
  map := tCorridor α
  map_id _ := Room.hom_ext rfl
    (CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ =>
      @Subsingleton.elim _ (Discrete.instSubsingletonDiscreteHom _ _) _ _))
  map_comp _ _ := Room.hom_ext rfl
    (CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ =>
      @Subsingleton.elim _ (Discrete.instSubsingletonDiscreteHom _ _) _ _))

/-- Classic form, partial encoders. -/
def mClassic (α : Type) : ClassicInstitution Sig := ClassicInstitution.ofRoomFunctor (mInst α)

/-- Classic form, total encoders. -/
def tClassic (α : Type) : ClassicInstitution Sig := ClassicInstitution.ofRoomFunctor (tInst α)

/-- A total model satisfies a sentence exactly when its partial view does. -/
theorem tsat_iff_msat {A : Sig} (T : TModel α A) (φ : MSen α A) : TSat T φ ↔ MSat T.toMModel φ := Iff.rfl

/-- The partial view commutes with reducts. -/
theorem toMModel_reduct {A B : Sig} (σ : A ⟶ B) (T : TModel α B) :
    (T.reduct σ).toMModel = T.toMModel.reduct σ := rfl

/-- `compresses n μ`: coverage, a positive denominator, and a strictly smaller weighted length. -/
theorem msat_compresses_iff {A : Sig} (M : MModel α A) (n : A.Name) (μ : Measured α) :
    MSat M (compresses n μ) ↔
      Covers (M.enc n) μ.law ∧ 0 < weightedSize μ.size μ.law ∧
        weightedEncoded (M.enc n) μ.law < weightedSize μ.size μ.law := by
  simp [MSat, Measured.Below, AggregateBelow]

/-- Satisfaction depends only on the positive-weight part of the law. -/
theorem msat_positivePart_iff {A : Sig} (M : MModel α A) (n : A.Name) (μ : Measured α) (p q : Nat) :
    MSat M (n, μ.positivePart, p, q) ↔ MSat M (n, μ, p, q) :=
  Measured.below_positivePart_iff μ (M.enc n) p q

/-- In a model of a measured sentence, positive-weight plaintexts encode and decode back. -/
theorem decodes_of_msat {A : Sig} {M : MModel α A} {φ : MSen α A} (h : MSat M φ) :
    ∀ p ∈ φ.2.1.law, 0 < p.2 → ∃ stored, M.enc φ.1 p.1 = some stored ∧ (M.code φ.1).rel stored p.1 := by
  intro p hp pos
  obtain ⟨stored, hs⟩ := Option.isSome_iff_exists.mp (h.1 p hp pos)
  exact ⟨stored, hs, M.sound φ.1 p.1 stored hs⟩

/-- A zero threshold denominator never gives a measured sentence (partial encoders). -/
theorem msat_q_zero {A : Sig} (M : MModel α A) (n : A.Name) (μ : Measured α) (p : Nat) :
    ¬ MSat M (n, μ, p, 0) := q_zero_not_below _ _ _ _

/-- A zero threshold denominator never gives a measured sentence (total encoders). -/
theorem tsat_q_zero {A : Sig} (T : TModel α A) (n : A.Name) (μ : Measured α) (p : Nat) :
    ¬ TSat T (n, μ, p, 0) := q_zero_not_below _ _ _ _

/-- A lawful code on `Nat` writing `x` as `x + 2` zero bytes. -/
def padCode : Lossless Nat :=
  ⟨fun s x => s = List.replicate (x + 2) 0, by
    intro x y s hx hy
    have := congrArg List.length (hx.symm.trans hy)
    simp only [List.length_replicate] at this
    omega⟩

/-- Its total encoder, as a one-name total model. -/
def padModel : TModel Nat ⟨Unit⟩ := ⟨fun _ => padCode, fun _ x => List.replicate (x + 2) 0, fun _ _ => rfl⟩

/-- One plaintext `1` of size `1`. -/
def oneLaw : Measured Nat := ⟨[(1, 1)], fun _ => 1⟩

/-- Regression: the model encodes a size-1 plaintext in 3 bytes. The bare `q = 0`
inequality holds, but no measured sentence does at `1 / 0` or at `1 / 1`. -/
theorem tsat_q_zero_regression :
    0 * weightedEncoded (fun x => some (padModel.enc () x)) oneLaw.law < 1 * weightedSize oneLaw.size oneLaw.law ∧
      ¬ TSat padModel ((), oneLaw, 1, 0) ∧ ¬ TSat padModel ((), oneLaw, 1, 1) := by
  refine ⟨by decide, tsat_q_zero _ _ _ _, ?_⟩
  intro h
  have := h.2.2.2
  revert this
  decide

end Silmaril.Formats.Compression.Lossless.Inst
