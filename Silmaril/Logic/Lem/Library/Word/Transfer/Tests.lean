module

import Silmaril.Logic.Lem.Library.Word.Transfer.Thms
import Silmaril.Logic.Lem.Library.Word.Bodies.Examples

/-! # Signed widening, narrowing and a redundant input prefix -/

namespace Silmaril.Logic.Lem.Library.Word.Transfer
open Bodies Examples Core

example (t) : recast shapes t 8 (15#4) = 255#8 := by
  rw [recast_signed shapes t _ (by decide) (by decide)]
  decide

example (t) : recast shapes t 8 (15#4) ≠ (15#4).setWidth 8 := by
  rw [ne_eq, recast_unsigned_iff shapes t _ (by decide) (by decide)]
  decide

example (t) : recast shapes t 3 (15#4) = (15#4).setWidth 3 :=
  (recast_unsigned_iff shapes t _ (by decide) (by decide)).mpr (Or.inl (by decide))

example (t) : let y := BitSeq.mk (some 4) true [false,true]
    represent shapes t (project shapes t 4 (iso shapes y)) ≠ iso shapes y := by
  dsimp only
  rw [ne_eq, exact_iff shapes t (by decide)]
  decide

-- A single mathematical profile supports both nominal widths.
private def widths : TyEnv 2 := fun i => if i = 0 then index 4 else index 8

example : dimindex.width (widths 0) = 4 ∧ dimindex.width (widths 1) = 8 :=
  ⟨dimindex.size 4 (by decide) rfl, dimindex.size 8 (by decide) rfl⟩

example (t) (b : Backend) (V : HOL4.FromLem.Family.Vocabulary 2) :
    let a := Conversion.castUnsigned
    letI := dimindex.types .unit
    let e := a.symbol
    let hol := HOL4.FromLem.Family.read V e.body e.name (model b dimindex .unit) widths
    let isa := ToIsabelle.value (ToIsabelle.encodeTable (model b dimindex .unit)) e.body widths
    a.Compares shapes t dimindex .unit widths hol ∧
      a.Compares shapes t dimindex .unit widths ((ToIsabelle.nativeEquiv _ widths _).symm isa) :=
  Conversion.targets shapes t .castUnsigned dimindex .unit b V widths

end Silmaril.Logic.Lem.Library.Word.Transfer
