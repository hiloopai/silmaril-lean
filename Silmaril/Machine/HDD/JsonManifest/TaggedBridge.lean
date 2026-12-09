module

public import Silmaril.Prelude.Bytes.Thms
public import Silmaril.Prelude.PackedNat.Bytes.Thms
public import Silmaril.Prelude.TaggedSegments.Thms

/-! Pure arithmetic bridge for packed dependent segments.

The source reader is supplied by a caller. This module contains no file elaboration and can be
built by the normal Silmaril library. -/

@[expose] public section

namespace Silmaril.Machine.HDD.JsonManifest.TaggedBridge

open Silmaril Silmaril.TaggedSegments

/-- Exact bounded check for one packed dependent leaf against a kernel-byte source. -/
def packedCheck {n : Nat} (source : KBytes) (off : Nat) (x : PackedNat (8 * n)) : Bool :=
  source.wf && off + n ≤ source.len &&
    KBytes.sameBytes 64 (source.slice off n) (.leaf n x.val)

/-- A passing packed check gives exact bytes for the selected range. -/
theorem packedCheck_bytes {n : Nat} {source : KBytes} {off : Nat}
    (x : PackedNat (8 * n)) (hsource : source.wf = true)
    (h : packedCheck source off x = true) :
    (source.slice off n).toList = x.toListLE := by
  simp only [packedCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  have hbound : off + n ≤ source.len := h.1.2
  have hsame : KBytes.sameBytes 64 (source.slice off n) (.leaf n x.val) = true := h.2
  have hs := KBytes.toList_eq_of_sameBytes 64 _ _
    (KBytes.wf_slice source off n hsource hbound) rfl hsame
  rw [PackedNat.toListLE]
  have hn : 8 * n / 8 = n := by omega
  rw [hn]
  exact hs

end Silmaril.Machine.HDD.JsonManifest.TaggedBridge
