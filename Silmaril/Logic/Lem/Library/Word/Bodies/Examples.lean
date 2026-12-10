module

public import Silmaril.Logic.Lem.Library.Word.Bodies.Targets
public import Silmaril.Logic.Lem.Standard.Carriers

/-! # A datatype allocation and discriminating uses of the Word certificates -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Word.Bodies
open Core Representation

/-- Apply the certificates on the carriers of a real Standard preparation. -/
def prepared {t} (p : Standard.Prepared t) (s : Recognized p.groups) : Shapes (Scalar.types p.types) :=
  p.scalars.eq_types.symm ▸ s.toShapes

namespace Examples

def maybeOk := (maybeGroup []).check?.get (by decide +kernel)
def seqOk := (group [maybeHead] List.mem_cons_self).check?.get (by decide +kernel)
@[instance_reducible] def base := seqOk.install (maybeOk.install .unit)

def shapes : Shapes (Scalar.types base) where
  prior := []
  old := [maybeHead]
  mem := List.mem_cons_self
  maybeLaw := (maybeOk.realizes .unit).congr (by simp [Datatype.Agrees]) (by
    intro i; have hi : i = 0 := Fin.eq_zero i; subst i
    exact seqOk.agrees _ maybeHead List.mem_cons_self)
  sequenceLaw := (seqOk.realizes (maybeOk.install .unit)).congr (by
    intro c h; change c ∈ [maybeHead] at h; cases List.mem_singleton.mp h; rfl)
    (by intro i; have hi : i = 0 := Fin.eq_zero i; subst i; rfl)

example (t) : Compiled.resizeBitSeq shapes t (option shapes .nat (some (0 : Nat)))
    (iso shapes ⟨none,true,[false,true]⟩) = iso shapes ⟨none,true,[false]⟩ := by
  rw [resize_zero]; rfl

example (t) (x : BitSeq) : Compiled.bitSeqNot shapes t (Compiled.bitSeqNot shapes t (iso shapes x)) = iso shapes x := by
  rw [invert_eq, invert_eq, BitSeq.complement_twice]

example (t) : readSeq shapes t (writeSeq shapes t (option shapes .nat (some (3 : Nat))) (-5)) = 3 := by
  erw [read_write_finite shapes t (-5) (n := 3) (by decide)]; decide

example (t) (i : Int) : readSeq shapes t (writeSeq shapes t (option shapes .nat (some (0 : Nat))) i) = i := by
  erw [write_zero, read_write_unbounded]

end Examples
end Silmaril.Logic.Lem.Library.Word.Bodies
