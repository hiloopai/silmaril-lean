module

public import Silmaril.Calculi.BusyBeaver.BinaryLambda.STLC.Enumeration.Defs
import all Silmaril.Calculi.BusyBeaver.BinaryLambda.Defs
import Silmaril.Calculi.BusyBeaver.BinaryLambda.STLC.Decidability.Thms
import Silmaril.Calculi.BusyBeaver.BinaryLambda.Thms
import Mathlib.Data.List.Nodup

public section

namespace Silmaril.Calculi.BusyBeaver.BinaryLambda.STLC.Proofs

private theorem mem_wordsOfSize {bits : List Bool} {size : Nat} :
    bits ∈ wordsOfSize size ↔ bits.length = size := by
  induction size generalizing bits with
  | zero => simp [wordsOfSize]
  | succ size ih =>
      cases bits with
      | nil => simp [wordsOfSize]
      | cons bit bits => cases bit <;> simp [wordsOfSize, ih]

private theorem wordsOfSize_nodup (size : Nat) : (wordsOfSize size).Nodup := by
  induction size with
  | zero => simp [wordsOfSize]
  | succ size ih =>
      simp only [wordsOfSize]
      apply List.Nodup.append (ih.map List.cons_injective) (ih.map List.cons_injective)
      simp [List.disjoint_left]

theorem enumerateCodes_nodup (size : Nat) (accept : Term → Bool) :
    (enumerateCodes size accept).Nodup := (wordsOfSize_nodup size).filter _

theorem mem_enumerateCodes {bits : List Bool} {size : Nat} {accept : Term → Bool} :
    bits ∈ enumerateCodes size accept ↔
      bits.length = size ∧ ∃ term, bits = encode term ∧ accept term = true := by
  simp only [enumerateCodes, List.mem_filter, mem_wordsOfSize, ← decode_eq_some_iff]
  cases h : decode bits <;> simp [Option.any]

theorem closedCounts_through_ten :
    (List.range 11).map (fun n => (closedTypableCodes n).length) =
      [0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 5] := by decide +kernel

theorem counts_through_ten :
    (List.range 11).map (fun n => (typableCodes n).length) =
      [0, 0, 1, 1, 2, 2, 3, 5, 8, 13, 22] := by decide +kernel

end Silmaril.Calculi.BusyBeaver.BinaryLambda.STLC.Proofs
