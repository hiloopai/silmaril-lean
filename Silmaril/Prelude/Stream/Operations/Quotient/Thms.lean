module

public import Silmaril.Prelude.Stream.Operations.Quotient.Defs
import Silmaril.Prelude.Stream.Operations.Thms

public section

namespace Silmaril.Streams

namespace FiniteView.Prefix

variable {α : Type} {rep : StreamRepresentation α}

@[simp] theorem toObserved_ofObserved (q : Observed Bool) :
    (ofObserved (rep := rep) q).toObserved = q :=
  (observedEquiv rep).apply_symm_apply q

@[simp] theorem toObserved_cat (s t : Prefix rep) :
    (s.cat t).toObserved = s.toObserved.cat t.toObserved := by
  simp [cat]

@[simp] theorem toObserved_take (s : Prefix rep) (count : Nat) :
    (s.take count).toObserved = s.toObserved.take count := by
  simp [take]

@[simp] theorem toObserved_drop (s : Prefix rep) (count : Nat) :
    (s.drop count).toObserved = s.toObserved.drop count := by
  simp [drop]

@[simp] theorem toObserved_slice (s : Prefix rep) (start count : Nat) :
    (s.slice start count).toObserved = s.toObserved.slice start count := by
  simp [slice]

@[simp] theorem toObserved_memcpy (dst src : Prefix rep) (dstStart srcStart count : Nat) :
    (dst.memcpy dstStart src srcStart count).toObserved =
      dst.toObserved.memcpy dstStart src.toObserved srcStart count := by
  simp [memcpy]

@[simp] theorem toObserved_memset (s : Prefix rep) (start count : Nat) (value : Bool) :
    (s.memset start count value).toObserved = s.toObserved.memset start count value := by
  simp [memset]

theorem memchr_toObserved (s : Prefix rep) (start count : Nat) (value : Bool) :
    s.memchr start count value = s.toObserved.memchr start count value := rfl

theorem memcmp_toObserved (s t : Prefix rep) (start otherStart count : Nat) :
    s.memcmp start t otherStart count =
      s.toObserved.memcmp start t.toObserved otherStart count := rfl

theorem toObserved_split (s : Prefix rep) :
    (s.split.1.toObserved, s.split.2.toObserved) = s.toObserved.split := by
  simp [split]

theorem split_lengths (s : Prefix rep) :
    s.split.1.toObserved.length = splitLeftLength s.toObserved.length ∧
    s.split.2.toObserved.length = s.toObserved.length - splitLeftLength s.toObserved.length := by
  simpa [split] using Observed.split_lengths s.toObserved

theorem split_reconstruct (s : Prefix rep) : s.split.1.cat s.split.2 = s :=
  (observedEquiv rep).injective <|
    show (s.split.1.cat s.split.2).toObserved = s.toObserved by
      simpa [split] using Observed.split_reconstruct s.toObserved

end FiniteView.Prefix

namespace ByteAlignedView.Prefix

@[simp] theorem toObserved_ofObserved (q : Observed UInt8) :
    (ofObserved q).toObserved = q :=
  observedEquiv.apply_symm_apply q

@[simp] theorem toObserved_cat (s t : Prefix) :
    (s.cat t).toObserved = s.toObserved.cat t.toObserved := by
  simp [cat]

@[simp] theorem toObserved_take (s : Prefix) (count : Nat) :
    (s.take count).toObserved = s.toObserved.take count := by
  simp [take]

@[simp] theorem toObserved_drop (s : Prefix) (count : Nat) :
    (s.drop count).toObserved = s.toObserved.drop count := by
  simp [drop]

@[simp] theorem toObserved_slice (s : Prefix) (start count : Nat) :
    (s.slice start count).toObserved = s.toObserved.slice start count := by
  simp [slice]

@[simp] theorem toObserved_memcpy (dst src : Prefix) (dstStart srcStart count : Nat) :
    (dst.memcpy dstStart src srcStart count).toObserved =
      dst.toObserved.memcpy dstStart src.toObserved srcStart count := by
  simp [memcpy]

@[simp] theorem toObserved_memset (s : Prefix) (start count : Nat) (value : UInt8) :
    (s.memset start count value).toObserved = s.toObserved.memset start count value := by
  simp [memset]

theorem memchr_toObserved (s : Prefix) (start count : Nat) (value : UInt8) :
    s.memchr start count value = s.toObserved.memchr start count value := rfl

theorem memcmp_toObserved (s t : Prefix) (start otherStart count : Nat) :
    s.memcmp start t otherStart count =
      s.toObserved.memcmp start t.toObserved otherStart count := rfl

theorem toObserved_split (s : Prefix) :
    (s.split.1.toObserved, s.split.2.toObserved) = s.toObserved.split := by
  simp [split]

theorem split_lengths (s : Prefix) :
    s.split.1.toObserved.length = splitLeftLength s.toObserved.length ∧
    s.split.2.toObserved.length = s.toObserved.length - splitLeftLength s.toObserved.length := by
  simpa [split] using Observed.split_lengths s.toObserved

theorem split_reconstruct (s : Prefix) : s.split.1.cat s.split.2 = s :=
  observedEquiv.injective <|
    show (s.split.1.cat s.split.2).toObserved = s.toObserved by
      simpa [split] using Observed.split_reconstruct s.toObserved

end ByteAlignedView.Prefix

end Silmaril.Streams
