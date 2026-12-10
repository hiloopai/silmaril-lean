module

public import Silmaril.Machine.ArchFragment.X86.StateImage.Kernel.Codec

public section

namespace Silmaril.Proofs.Machine.ArchFragment.X86.StateImage.Kernel
open Silmaril.Machine.ArchFragment.X86.StateImage
open Silmaril.Machine.ArchFragment.X86.StateImage.Kernel

theorem pack_read (x : Image descriptor) :
    pack (base x) (limit x) (access x) (flags x) = x := by
  cases x with
  | mk w =>
    unfold pack
    congr 1
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    change i < 64 at hi
    change _ = (word ⟨w⟩).getLsbD i
    simp only [base, limit, access, flags, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
    repeat' first | omega | split
    all_goals simp (disch := omega) only [decide_eq_true, Bool.true_and] <;> congr 1 <;> omega

theorem read_pack (b : BitVec 32) (l : BitVec 20) (a : BitVec 8) (f : BitVec 4) :
    base (pack b l a f) = b ∧ limit (pack b l a f) = l ∧
    access (pack b l a f) = a ∧ flags (pack b l a f) = f := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [base, limit, access, flags, word, pack, BitVec.getLsbD_append,
      BitVec.getLsbD_extractLsb']
    repeat' first | omega | split
    all_goals simp (disch := omega) only [decide_eq_true, Bool.true_and] <;> congr 1 <;> omega

end Silmaril.Proofs.Machine.ArchFragment.X86.StateImage.Kernel
