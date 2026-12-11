module

public import Silmaril.X86.Intrinsics.Permute.Defs
import Silmaril.X86.Intrinsics.Words.Thms

public section

namespace Silmaril.Proofs.X86.Intrinsics

open Silmaril.X86.Intrinsics Silmaril.X86.Datatype

theorem expand_compress {bits : Nat} {s : WordSize} (p : Words bits s)
    (x tail old : BitVec bits) (m : Mask) :
    p.expand (p.compress x tail m) old m = p.blendK old x m := by
  unfold Words.expand Words.blendK
  apply p.write_congr
  intro i hi
  have hm : i ∈ p.selected m := by simp [Words.selected, hi]
  have hk := List.idxOf_lt_length_of_mem hm
  have hn : (p.selected m).length ≤ bits / s.bits := by
    simpa [Words.selected] using
      List.length_filter_le (fun j : p.Index => m.active j.val) (List.finRange _)
  simp [Words.pick, lt_of_lt_of_le hk hn, Words.compress, List.getElem?_eq_getElem hk,
    List.getElem_idxOf]

end Silmaril.Proofs.X86.Intrinsics
