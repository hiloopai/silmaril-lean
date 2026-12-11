module

public import Silmaril.Logic.Lem.Reconstruction.Whole.Readings
import Silmaril.Proofs.Logic.Lem.Reconstruction.Whole.Readings

/-! # Recover the exact readings from a successful compact coverage check -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Whole
open Elaboration
variable {P : Profile} {A : Alignment P} {r : Option Rules} {D : Core.TypeModel}
    {w v : World} {t : Surface.Target} {reg out : Registry} {fs : List Surface.File}

/-- Determinacy is relative to the reader and saved term. It makes no
uniqueness claim about other profiles or installation contracts. -/
theorem Saved.Reading.unique {R : ReaderAt A r D} {b : Saved w} (x y : Saved.Reading R b) : x = y :=
  Proofs.unique R x y

variable (R : ReaderAt A r D)

theorem ReaderAt.readFiles_isSome (c : Files t reg w fs out v) (hr : w.rules = r) (hd : w.types = D) :
    (R.readFiles? c hr hd).isSome = (R.files? c hr hd).isSome :=
  Proofs.files R c hr hd

theorem ReaderAt.readBuild_isSome (b : Build t reg w fs) (hr : w.rules = r) (hd : w.types = D) :
    (R.readBuild? b hr hd).isSome = (R.files? b.files hr hd).isSome := by
  rw [ReaderAt.readBuild?, Option.isSome_map, R.readFiles_isSome]

/-- Existing compact proofs can request the data-retaining traversal. -/
def ReaderAt.certificate (b : Build t reg w fs) (hr : w.rules = r) (hd : w.types = D)
    (ok : (R.files? b.files hr hd).isSome) : Certificate R b :=
  (R.readBuild? b hr hd).get ((R.readBuild_isSome b hr hd).trans ok)

end Silmaril.Logic.Lem.Reconstruction.Whole
