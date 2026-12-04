module

public import Silmaril.Machine.Abi.Linux.Siginfo.Segv.Defs

/-! # Proofs and executable checks for the Linux SIGSEGV `si_code` codec -/

@[expose] public section

namespace Silmaril.Machine.Abi.Linux.Siginfo.Segv

open Silmaril.Machine.Abi.Linux (CInt)

def encodeKnown : Known → CInt
  | .generic name => genericCInt name
  | .segv name => segvCInt name

theorem genericOf_segvInt (name : SegvName) : genericOf (segvInt name) = none := by
  cases name <;> decide

theorem genericOf_one : genericOf 1 = none := by decide
theorem genericOf_two : genericOf 2 = none := by decide
theorem genericOf_three : genericOf 3 = none := by decide
theorem genericOf_four : genericOf 4 = none := by decide

theorem decodeSigsegv_encodeKnown (kind : Known) :
    decodeSigsegv (encodeKnown kind) = .known kind (encodeKnown kind) := by
  cases kind with
  | generic name =>
    cases name <;>
      simp [decodeSigsegv, encodeKnown, genericOf, genericNames,
        genericCInt, genericInt, CInt.signed]
  | segv name =>
    cases name with
    | mapErr =>
      simp [decodeSigsegv, encodeKnown, genericOf_one, segvOf, segvNames,
        segvCInt, segvInt, CInt.signed]
    | accErr =>
      simp [decodeSigsegv, encodeKnown, genericOf_two, segvOf, segvNames,
        segvCInt, segvInt, CInt.signed]
    | bndErr =>
      simp [decodeSigsegv, encodeKnown, genericOf_three, segvOf, segvNames,
        segvCInt, segvInt, CInt.signed]
    | pkuErr =>
      simp [decodeSigsegv, encodeKnown, genericOf_four, segvOf, segvNames,
        segvCInt, segvInt, CInt.signed]

theorem decodeSigsegv_unknown (raw : CInt)
    (genericUnknown : genericOf raw.signed = none)
    (segvUnknown : segvOf raw.signed = none) :
    decodeSigsegv raw = .unknown raw := by
  simp [decodeSigsegv, genericUnknown, segvUnknown]

example : SI_USER.signed = 0 := by
  simp [SI_USER, genericCInt, genericInt, CInt.signed]
example : SI_KERNEL.signed = 128 := by
  simp [SI_KERNEL, genericCInt, genericInt, CInt.signed]
example : SI_QUEUE.signed = -1 := by
  simp [SI_QUEUE, genericCInt, genericInt, CInt.signed]
example : SEGV_MAPERR.signed = 1 := by
  simp [SEGV_MAPERR, segvCInt, segvInt, CInt.signed]
example : SEGV_ACCERR.signed = 2 := by
  simp [SEGV_ACCERR, segvCInt, segvInt, CInt.signed]
example : SEGV_BNDERR.signed = 3 := by
  simp [SEGV_BNDERR, segvCInt, segvInt, CInt.signed]
example : SEGV_PKUERR.signed = 4 := by
  simp [SEGV_PKUERR, segvCInt, segvInt, CInt.signed]

example : decodeSigsegv SI_USER = .known (.generic .user) SI_USER := by
  exact decodeSigsegv_encodeKnown (.generic .user)
example : decodeSigsegv (CInt.mk (BitVec.ofInt 32 (-1))) =
    .known (.generic .queue) (CInt.mk (BitVec.ofInt 32 (-1))) := by
  exact decodeSigsegv_encodeKnown (.generic .queue)
example : decodeSigsegv SI_KERNEL = .known (.generic .kernel) SI_KERNEL := by
  exact decodeSigsegv_encodeKnown (.generic .kernel)
example : decodeSigsegv SEGV_MAPERR = .known (.segv .mapErr) SEGV_MAPERR := by
  exact decodeSigsegv_encodeKnown (.segv .mapErr)
example : decodeSigsegv SEGV_ACCERR = .known (.segv .accErr) SEGV_ACCERR := by
  exact decodeSigsegv_encodeKnown (.segv .accErr)
example : decodeSigsegv SEGV_BNDERR = .known (.segv .bndErr) SEGV_BNDERR := by
  exact decodeSigsegv_encodeKnown (.segv .bndErr)
example : decodeSigsegv SEGV_PKUERR = .known (.segv .pkuErr) SEGV_PKUERR := by
  exact decodeSigsegv_encodeKnown (.segv .pkuErr)

example : decodeSigsegv (CInt.mk (BitVec.ofInt 32 (-8))) =
    .unknown (CInt.mk (BitVec.ofInt 32 (-8))) := by
  apply decodeSigsegv_unknown
  · simp [genericOf, genericNames, genericInt, CInt.signed]
  · simp [segvOf, segvNames, segvInt, CInt.signed]

example : decodeSigsegv (CInt.mk (BitVec.ofInt 32 127)) =
    .unknown (CInt.mk (BitVec.ofInt 32 127)) := by
  apply decodeSigsegv_unknown
  · simp [genericOf, genericNames, genericInt, CInt.signed]
  · simp [segvOf, segvNames, segvInt, CInt.signed]

example : decodeSigsegv (CInt.mk (BitVec.ofInt 32 (1 <<< 31))) =
    .unknown (CInt.mk (BitVec.ofInt 32 (1 <<< 31))) := by
  apply decodeSigsegv_unknown
  · simp [genericOf, genericNames, genericInt, CInt.signed]
  · simp [segvOf, segvNames, segvInt, CInt.signed]

end Silmaril.Machine.Abi.Linux.Siginfo.Segv
