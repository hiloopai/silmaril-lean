module

public import Silmaril.Formats.Compression.Lossless.Institution.Carrier.Defs
public import Silmaril.Formats.Compression.Lossless.Core.Defs
public import Silmaril.Formats.Compression.Lossless.Reindex.Thms
public import Silmaril.Formats.Compression.Lossless.Analysis.Law.Defs

/-! # The lossless measured-carrier institution

The lossless variant of the measured-carrier institution (`CarrierInst`, whose
models are bare encoders and may be lossy).

- **Signatures** `ESig` are measured carriers. **Morphisms** are size-preserving
  **embeddings**: injective maps that preserve the measure.
- **Models** carry a lawful code (`Lossless`) and a deterministic encoder that is
  sound for it: partial (`LModel`) or total (`LTModel`).
- **Reduct** along an embedding pulls the code back. The pullback is lawful
  because the map is injective (`Rel.pull_lawful`); along a non-injective map it
  need not be (`Rel.pull_not_lawful`), which is why morphisms are embeddings.
  The encoder is restricted.
- **Sentences** and **satisfaction** are those of `CarrierInst` on the
  underlying measured carrier and the model's encoder. Forgetting the code is
  `toPModel`. -/

@[expose] public section

namespace Silmaril.Formats.Compression.Lossless.CarrierInst.Lawful

open CategoryTheory
open Silmaril.Formats.Compression.Lossless.Analysis

/-- A measured carrier, morphisms being embeddings. -/
structure ESig where
  sig : MSig

/-- A size-preserving embedding. -/
@[ext] structure ESig.Hom (A B : ESig) where
  map : A.sig.Carrier → B.sig.Carrier
  injective : Function.Injective map
  preserves : ∀ x, B.sig.size (map x) = A.sig.size x

instance : Category ESig where
  Hom := ESig.Hom
  id _ := ⟨id, fun _ _ h => h, fun _ => rfl⟩
  comp f g := ⟨g.map ∘ f.map, fun _ _ h => f.injective (g.injective h),
    fun x => (g.preserves _).trans (f.preserves x)⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- The underlying measure-preserving map. -/
def ESig.Hom.toHom {A B : ESig} (f : A ⟶ B) : A.sig ⟶ B.sig := ⟨f.map, f.preserves⟩

/-- Forget injectivity. -/
def forget : ESig ⥤ MSig where
  obj A := A.sig
  map f := ESig.Hom.toHom f

/-- A lawful code with a sound partial encoder. -/
structure LModel (A : ESig) : Type 1 where
  code : Lossless A.sig.Carrier
  enc : A.sig.Carrier → Option Bytes
  sound : EncoderSound code.rel enc

/-- A lawful code with a sound total encoder. -/
structure LTModel (A : ESig) : Type 1 where
  code : Lossless A.sig.Carrier
  enc : A.sig.Carrier → Bytes
  sound : ∀ x, code.rel (enc x) x

/-- Reduct along an embedding: pull the code back, restrict the encoder. -/
def LModel.reduct {A B : ESig} (f : A ⟶ B) (M : LModel B) : LModel A :=
  ⟨⟨Rel.pull f.map M.code.rel, Rel.pull_lawful (S := M.code.rel) f.injective M.code.lawful⟩,
    M.enc ∘ f.map, fun x stored h => M.sound (f.map x) stored h⟩

/-- Reduct of a total model. -/
def LTModel.reduct {A B : ESig} (f : A ⟶ B) (T : LTModel B) : LTModel A :=
  ⟨⟨Rel.pull f.map T.code.rel, Rel.pull_lawful (S := T.code.rel) f.injective T.code.lawful⟩,
    T.enc ∘ f.map, fun x => T.sound (f.map x)⟩

/-- Forget the code: an observational encoder model. -/
def LModel.toPModel {A : ESig} (M : LModel A) : PModel A.sig := ⟨M.enc⟩

/-- Forget the code of a total model. -/
def LTModel.toTModel {A : ESig} (T : LTModel A) : TModel A.sig := ⟨T.enc⟩

/-- A total model as a partial one. -/
def LTModel.toLModel {A : ESig} (T : LTModel A) : LModel A :=
  ⟨T.code, fun x => some (T.enc x), fun x _ h => Option.some.inj h ▸ T.sound x⟩

/-- Sentences: those of the underlying measured carrier. -/
abbrev Sen (A : ESig) := CarrierInst.Sen A.sig

/-- Translation along the underlying measure-preserving map. -/
def Sen.map {A B : ESig} (f : A ⟶ B) (φ : Sen A) : Sen B := CarrierInst.Sen.map f.toHom φ

/-- Satisfaction: the encoder meets the strict aggregate bound. -/
def LSat {A : ESig} (M : LModel A) (φ : Sen A) : Prop := PSat M.toPModel φ

/-- Satisfaction for total models. -/
def LTSat {A : ESig} (T : LTModel A) (φ : Sen A) : Prop := TSat T.toTModel φ

end Silmaril.Formats.Compression.Lossless.CarrierInst.Lawful
