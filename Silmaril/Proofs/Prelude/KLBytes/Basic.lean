module

public import Silmaril.Prelude.KLBytes.Defs
import Init.Omega

@[expose] public section

namespace Silmaril.Proofs.Prelude.KLBytes

open Silmaril.KLBytes

theorem lineOfOffset?_eq (t : Silmaril.KLBytes) (off : Nat) :
    t.lineOfOffset? off =
      if off ≤ t.byteCount then some ((t.toBytes.toList.take off).count 0x0A) else none := by
  by_cases h : off ≤ t.byteCount
  · simp only [Silmaril.KLBytes.lineOfOffset?, h, dite_eq_left, ite_eq_left, lfCount_eq, slice,
      ofBytes]
    rw [KBytes.toList_slice _ _ _ t.bytes_wf (show 0 + off ≤ t.byteCount by omega), List.drop_zero]
  · simp [Silmaril.KLBytes.lineOfOffset?, h]

private theorem scan_isSome (bs : List UInt8) (line off : Nat) :
    (lineStart?.scan bs line off).isSome ↔ line ≤ bs.count 0x0A := by
  induction bs generalizing line off with
  | nil => cases line <;> simp [lineStart?.scan]
  | cons b bs ih =>
    cases line with
    | zero => simp [lineStart?.scan]
    | succ line =>
      simp only [lineStart?.scan, ih, List.count_cons]
      split <;> omega

theorem lineStart?_isSome (t : Silmaril.KLBytes) (line : Nat) :
    (t.lineStart? line).isSome ↔ line < t.lineCount := by
  simpa only [lineStart?, lineCount, lfCount_eq, Nat.lt_succ_iff] using
    scan_isSome t.toBytes.toList line 0

private theorem scan_succ (bs : List UInt8) (line off : Nat) :
    lineStart?.scan bs line (off + 1) = (lineStart?.scan bs line off).map Nat.succ := by
  induction bs generalizing line off with
  | nil => cases line <;> rfl
  | cons b bs ih =>
    cases line with
    | zero => rfl
    | succ line => exact ih _ (off + 1)

private theorem scan_eq_some (bs : List UInt8) (line off : Nat) :
    lineStart?.scan bs line 0 = some off ↔
      off ≤ bs.length ∧ (bs.take off).count 0x0A = line ∧
        (off = 0 ∨ (bs.take (off - 1)).count 0x0A < line) := by
  induction bs generalizing line off with
  | nil => cases line <;> cases off <;> simp [lineStart?.scan]
  | cons b bs ih =>
    cases line with
    | zero => cases off <;> simp [lineStart?.scan]
    | succ line =>
      rw [lineStart?.scan, scan_succ]
      cases off with
      | zero => simp
      | succ off =>
        simp only [Option.map_eq_some_iff, Nat.succ.injEq,
          exists_eq_right, ih, List.length_cons, Nat.succ_le_succ_iff, List.take_succ_cons,
          List.count_cons, Nat.succ_ne_zero, false_or, Nat.succ_sub_one]
        cases off <;> simp only [List.take_zero, List.take_succ_cons, List.count_nil,
          List.count_cons, Nat.succ_sub_one, Nat.succ_ne_zero, false_or, true_or,
          Nat.zero_le, true_and]
        all_goals split <;> simp_all <;> omega

theorem lineStart?_eq_some (t : Silmaril.KLBytes) (line off : Nat) :
    t.lineStart? line = some off ↔
      off ≤ t.byteCount ∧ (t.toBytes.toList.take off).count 0x0A = line ∧
        (off = 0 ∨ (t.toBytes.toList.take (off - 1)).count 0x0A < line) := by
  simpa only [lineStart?, byteCount, KBytes.length_toList _ t.bytes_wf] using
    scan_eq_some t.toBytes.toList line off

end Silmaril.Proofs.Prelude.KLBytes
