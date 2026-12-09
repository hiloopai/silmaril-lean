module

public import Silmaril.Languages.Starlark.Functions.Builtins.BytesConstruction.Thms

public section

namespace Silmaril.Proofs.Languages.Starlark.Functions.Builtins.BytesElems

open Silmaril.Languages.Starlark.Lists
open Silmaril.Languages.Starlark.Lists.Iteration
open Silmaril.Languages.Starlark.Functions.Builtins

private theorem readsOctet (index : Nat) (byte : UInt8) :
    ReadsByte index (.scalar (.int byte.toNat)) (.ok byte) := by
  have bound := byte.toNat_lt_size
  change byte.toNat < 256 at bound
  have lo : (0 : Int) ≤ (byte.toNat : Int) := by omega
  have hi : (byte.toNat : Int) ≤ 255 := by omega
  simpa using (ReadsByte.integer (index := index) lo hi)

private theorem ordinalScan (payload : Array UInt8) (fuel offset index : Nat) :
    ScansBytes fuel (.stringElemOrds payload offset) index
      (if payload.size - offset ≤ fuel then .ok (payload.toList.drop offset)
       else .error (.bytesWorkLimit (index + fuel))) := by
  by_cases inBounds : offset < payload.size
  · have inList : offset < payload.toList.length := by simpa using inBounds
    cases fuel with
    | zero =>
      rw [ite_eq_right (by omega), Nat.add_zero]
      exact .cutoff (by simp [Cursor.exhausted, Nat.not_le.mpr inBounds])
    | succ n =>
      have step := ScansBytes.step (fuel := n) (index := index)
        (show (Cursor.stringElemOrds payload offset).advance = some
          (.scalar (.int (payload[offset]'inBounds).toNat), .stringElemOrds payload (offset + 1)) by
          simp [Cursor.advance, inBounds, byteOrdinal]) (readsOctet index (payload[offset]'inBounds))
        (ordinalScan payload n (offset + 1) (index + 1))
      by_cases fits : payload.size - offset ≤ n + 1
      · have next : payload.size - (offset + 1) ≤ n := by omega
        rw [ite_eq_left fits, List.drop_eq_getElem_cons inList, Array.getElem_toList]
        simpa [next, Except.map] using step
      · have next : ¬ payload.size - (offset + 1) ≤ n := by omega
        rw [ite_eq_right fits]
        simpa [next, Except.map, Nat.add_assoc, Nat.add_comm 1 n] using step
  · have exhausted : payload.toList.length ≤ offset := by simpa using Nat.le_of_not_lt inBounds
    rw [ite_eq_left (by omega), List.drop_of_length_le exhausted]
    exact .done (by simp [Cursor.exhausted, Nat.le_of_not_lt inBounds])
termination_by fuel

theorem rebuild_exact (payload : Array UInt8) (state : State) :
    bytesAt (.bytesElems payload) state =
      if payload.size ≤ bytesSequenceLimit then .ok (.bytes payload) state
      else .error (.bytesWorkLimit bytesSequenceLimit) state := by
  have scan := ordinalScan payload bytesSequenceLimit 0 0
  simp only [Nat.sub_zero, List.drop_zero, Nat.zero_add] at scan
  have ran := BuildsBytes.elems (state := state) scan
  have eq := (buildsBytes_iff ..).mp ran
  by_cases bound : payload.size ≤ bytesSequenceLimit
  · rw [ite_eq_left bound] at eq ⊢
    exact eq
  · rw [ite_eq_right bound] at eq ⊢
    exact eq

end Silmaril.Proofs.Languages.Starlark.Functions.Builtins.BytesElems
