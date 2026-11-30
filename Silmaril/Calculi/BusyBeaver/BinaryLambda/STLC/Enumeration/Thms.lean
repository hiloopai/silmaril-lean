module

public import Silmaril.Calculi.BusyBeaver.BinaryLambda.STLC.Decidability.Thms
public import Silmaril.Calculi.BusyBeaver.BinaryLambda.STLC.Enumeration.Defs
import Silmaril.Proofs.Calculi.BusyBeaver.BinaryLambda.STLC.Enumeration

/-!
# Exact-size lists of typable BLC codes

The finite fixtures check the entries for bit lengths zero through ten in
Figure 4 of [Grygiel–Lescanne](https://arxiv.org/abs/1401.0379v1).
-/

public section

namespace Silmaril.Calculi.BusyBeaver.BinaryLambda.STLC

variable {bits : List Bool} {size : Nat}

/-- A code occurs at most once, for any choice of filter. -/
theorem enumerateCodes_nodup (size : Nat) (accept : Term → Bool) :
    (enumerateCodes size accept).Nodup := Proofs.enumerateCodes_nodup size accept

/-- An exhaustive specification of the exact-size enumeration and filter. -/
theorem mem_enumerateCodes {accept : Term → Bool} :
    bits ∈ enumerateCodes size accept ↔
      bits.length = size ∧ ∃ term, bits = encode term ∧ accept term = true :=
  Proofs.mem_enumerateCodes

/-- The unrestricted list enumerates exactly the simply typable codes of the requested size. -/
theorem mem_typableCodes : bits ∈ typableCodes size ↔
    bits.length = size ∧ ∃ term, bits = encode term ∧ Typable Nat term := by
  simp only [typableCodes, mem_enumerateCodes, isTypable_iff]

/-- The closed list enumerates exactly the closed simply typable codes of the requested size. -/
theorem mem_closedTypableCodes : bits ∈ closedTypableCodes size ↔
    bits.length = size ∧ ∃ term, bits = encode term ∧ ClosedTypable Nat term := by
  simp only [closedTypableCodes, mem_enumerateCodes, isClosedTypable_iff]

/-- Figure 4's closed typable counts for bit lengths zero through ten. -/
theorem closedCounts_through_ten :
    (List.range 11).map (fun n => (closedTypableCodes n).length) =
      [0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 5] := Proofs.closedCounts_through_ten

/-- Figure 4's unrestricted typable counts for bit lengths zero through ten. -/
theorem counts_through_ten :
    (List.range 11).map (fun n => (typableCodes n).length) =
      [0, 0, 1, 1, 2, 2, 3, 5, 8, 13, 22] := Proofs.counts_through_ten

end Silmaril.Calculi.BusyBeaver.BinaryLambda.STLC
