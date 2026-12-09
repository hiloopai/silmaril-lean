module

public import Silmaril.Formats.Compression.Lossless.Total.Defs
import Silmaril.Proofs.Formats.Compression.Lossless.Compose

/-! Composition laws: lawful and total through both stages, associative,
unital, and monotone. Byte endocodecs form a monoid acting on codes, both for
lawful codes and for total ones. -/

public section

namespace Silmaril.Formats.Compression.Lossless

universe u

variable {α : Type u}

/-- Composition of lawful relations is lawful. -/
theorem Rel.andThen_lawful {R : Rel α} {C : Rel Bytes} (lr : R.Lawful) (lc : C.Lawful) :
    (R.andThen C).Lawful := by
  apply Proofs.Formats.Compression.Lossless.Compose.andThen_lawful <;> assumption

/-- The identity codec is a right unit. -/
theorem Rel.andThen_identity (R : Rel α) : R.andThen Rel.identity = R := by
  apply Proofs.Formats.Compression.Lossless.Compose.andThen_identity

/-- The identity codec is a left unit. -/
theorem Rel.identity_andThen (C : Rel Bytes) : Rel.identity.andThen C = C := by
  apply Proofs.Formats.Compression.Lossless.Compose.identity_andThen

/-- Composition is associative. -/
theorem Rel.andThen_assoc (R : Rel α) (C D : Rel Bytes) :
    (R.andThen C).andThen D = R.andThen (C.andThen D) := by
  apply Proofs.Formats.Compression.Lossless.Compose.andThen_assoc

/-- Composition is monotone in both stages. -/
theorem Rel.andThen_mono {R R' : Rel α} {C C' : Rel Bytes} (hr : R ≤ R') (hc : C ≤ C') :
    R.andThen C ≤ R'.andThen C' := by
  apply Proofs.Formats.Compression.Lossless.Compose.andThen_mono <;> assumption

/-- Composition keeps domain coverage. -/
theorem Rel.andThen_total {R : Rel α} {C : Rel Bytes} (tr : R.Total) (tc : C.Total) : (R.andThen C).Total := by
  apply Proofs.Formats.Compression.Lossless.Compose.andThen_total <;> assumption

/-- The identity codec covers every plaintext. -/
theorem Rel.identity_total : Rel.identity.Total := by
  apply Proofs.Formats.Compression.Lossless.Compose.identity_total

/-- Byte endocodecs form a monoid: `C * D` is `D` first, then `C`. -/
instance : Monoid (Lossless Bytes) where
  mul_assoc C D E := Lossless.ext (Rel.andThen_assoc E.rel D.rel C.rel).symm
  one_mul C := Lossless.ext (Rel.andThen_identity C.rel)
  mul_one C := Lossless.ext (Rel.identity_andThen C.rel)

/-- The monoid acts on codes by post-composition. -/
instance : MulAction (Lossless Bytes) (Lossless α) where
  one_smul L := Lossless.ext (Rel.andThen_identity L.rel)
  mul_smul C D L := Lossless.ext (Rel.andThen_assoc L.rel D.rel C.rel).symm

/-- Total byte endocodecs form a monoid. -/
instance : Monoid (TotalLossless Bytes) where
  mul_assoc C D E := TotalLossless.ext (Rel.andThen_assoc E.rel D.rel C.rel).symm
  one_mul C := TotalLossless.ext (Rel.andThen_identity C.rel)
  mul_one C := TotalLossless.ext (Rel.identity_andThen C.rel)

/-- Total byte endocodecs act on total codes. -/
instance : MulAction (TotalLossless Bytes) (TotalLossless α) where
  one_smul L := TotalLossless.ext (Rel.andThen_identity L.rel)
  mul_smul C D L := TotalLossless.ext (Rel.andThen_assoc L.rel D.rel C.rel).symm

/-- The action is post-composition. -/
theorem smul_def (C : Lossless Bytes) (L : Lossless α) : C • L = L.andThen C := rfl

/-- Multiplication is composition in function order. -/
theorem mul_def (C D : Lossless Bytes) : C * D = D.andThen C := rfl

/-- Forgetting totality commutes with composition. -/
theorem TotalLossless.toLossless_andThen (L : TotalLossless α) (C : TotalLossless Bytes) :
    (L.andThen C).toLossless = L.toLossless.andThen C.toLossless := rfl

end Silmaril.Formats.Compression.Lossless
