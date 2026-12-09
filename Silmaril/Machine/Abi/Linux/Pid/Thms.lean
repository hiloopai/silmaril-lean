module

public import Silmaril.Machine.Abi.Linux.Pid.Defs

@[expose] public section
namespace Silmaril.Machine.Abi.Linux.Pid
open Silmaril.Machine.Abi.Linux.Prot (CInt)

theorem native_cInt_roundtrip (value : CInt) :
    cIntFromNative (nativeFromCInt value) = value := by
  cases value with
  | mk raw =>
    apply congrArg (fun bits => CInt.mk bits)
    simp [nativeFromCInt]

lemma positiveOfRaw_encode (raw : CInt) (value : PositiveId)
    (h : positiveOfRaw raw = some value) : value.cInt = raw := by
  unfold positiveOfRaw at h
  dsimp at h
  split at h
  · split at h
    · have hv := Option.some.inj h
      rw [← hv]
      cases raw with
      | mk bits =>
        apply congrArg (fun bits => CInt.mk bits)
        simp only [PositiveId.nat, positiveOfNat]
        exact BitVec.ofNat_toNat 32 bits
    · simp_all
  · simp_all
lemma groupOfRaw_encode (raw : CInt) (value : GroupId)
    (h : groupOfRaw raw = some value) : value.cInt = raw := by
  unfold groupOfRaw at h
  dsimp at h
  split at h <;> simp_all
  · rcases h with ⟨hneg, hpos, hsome⟩
    rcases hsome with ⟨hfits, hlarge, hv⟩
    rw [← hv]
    unfold GroupId.cInt cIntOfNat
    cases raw with
    | mk bits =>
      apply congrArg (fun bits => CInt.mk bits)
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat]
      simp only [GroupId.nat]
      simp only [CInt.unsigned] at hneg
      change int32MinMagnitude < bits.toNat at hneg
      change (int32Modulus - (int32Modulus - bits.toNat)) % int32Modulus = bits.toNat
      have hbits : bits.toNat < int32Modulus := bits.isLt
      have hlt : int32Modulus - (int32Modulus - bits.toNat) < int32Modulus := by omega
      rw [Nat.mod_eq_of_lt hlt]
      omega
lemma cIntOfNat_eq_of_unsigned (raw : CInt) (n : Nat) (h : raw.unsigned = n) :
    cIntOfNat n = raw := by
  cases raw with
  | mk bits =>
    apply congrArg (fun bits => CInt.mk bits)
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]
    simp only [CInt.unsigned] at h
    rw [← h]
    exact Nat.mod_eq_of_lt bits.isLt

theorem shapePositive (raw : CInt) (value : PositiveId)
    (h : selectorShape raw = .positive value) : value.cInt = raw := by
  have hmaxLt : ¬ (int32Modulus - 1 < int32MinMagnitude) := by decide
  have hnum : ¬ (4294967295 < int32MinMagnitude) := by decide
  unfold selectorShape at h
  by_cases h0 : raw.unsigned = 0
  · simp_all
  by_cases hsmall : raw.unsigned < int32MinMagnitude
  · simp_all
    cases hp : positiveOfRaw raw with
    | none => simp_all
    | some p =>
        have heq : p = value := by simpa [hp] using h
        rw [← heq]
        exact positiveOfRaw_encode raw p hp
  · by_cases hall : raw.unsigned = int32Modulus - 1
    · simp_all
    have hall' : raw.unsigned ≠ 4294967295 := by simpa [int32Modulus] using hall
    by_cases hmin : raw.unsigned = int32MinMagnitude
    · simp_all
    · simp_all
      cases hg : groupOfRaw raw with
      | none => simp_all
      | some g => simp_all

theorem shapeCaller (raw : CInt) (h : selectorShape raw = .callerGroup) :
    cIntOfNat 0 = raw := by
  have hmaxLt : ¬ (int32Modulus - 1 < int32MinMagnitude) := by decide
  have hnum : ¬ (4294967295 < int32MinMagnitude) := by decide
  unfold selectorShape at h
  by_cases h0 : raw.unsigned = 0
  · exact cIntOfNat_eq_of_unsigned raw 0 h0
  by_cases hsmall : raw.unsigned < int32MinMagnitude
  · simp_all
    cases hp : positiveOfRaw raw <;> simp_all
  · by_cases hall : raw.unsigned = int32Modulus - 1
    · simp_all
    have hall' : raw.unsigned ≠ 4294967295 := by simpa [int32Modulus] using hall
    by_cases hmin : raw.unsigned = int32MinMagnitude
    · simp_all
    · simp_all
      cases hg : groupOfRaw raw <;> simp_all

theorem shapeAll (raw : CInt) (h : selectorShape raw = .allProcesses) :
    cIntOfNat (int32Modulus - 1) = raw := by
  have hmaxLt : ¬ (int32Modulus - 1 < int32MinMagnitude) := by decide
  have hnum : ¬ (4294967295 < int32MinMagnitude) := by decide
  unfold selectorShape at h
  by_cases h0 : raw.unsigned = 0
  · simp_all
  by_cases hsmall : raw.unsigned < int32MinMagnitude
  · simp_all
    cases hp : positiveOfRaw raw <;> simp_all
  · by_cases hall : raw.unsigned = int32Modulus - 1
    · exact cIntOfNat_eq_of_unsigned raw (int32Modulus - 1) hall
    · simp [int32Modulus] at h
      have hall' : raw.unsigned ≠ 4294967295 := by simpa [int32Modulus] using hall
      by_cases hmin : raw.unsigned = int32MinMagnitude
      · simp [hmin] at h
      · simp [hsmall, hmin, hall'] at h
        cases hg : groupOfRaw raw <;> simp_all

theorem shapeGroup (raw : CInt) (value : GroupId)
    (h : selectorShape raw = .processGroup value) : value.cInt = raw := by
  have hmaxLt : ¬ (int32Modulus - 1 < int32MinMagnitude) := by decide
  have hnum : ¬ (4294967295 < int32MinMagnitude) := by decide
  unfold selectorShape at h
  by_cases h0 : raw.unsigned = 0
  · simp_all
  by_cases hsmall : raw.unsigned < int32MinMagnitude
  · simp_all
    cases hp : positiveOfRaw raw <;> simp_all
  · by_cases hall : raw.unsigned = int32Modulus - 1
    · simp_all
    have hall' : raw.unsigned ≠ 4294967295 := by simpa [int32Modulus] using hall
    by_cases hmin : raw.unsigned = int32MinMagnitude
    · simp_all
    · simp_all
      cases hg : groupOfRaw raw with
      | none => simp_all
      | some g =>
          have heq : g = value := by simpa [hg] using h
          rw [← heq]
          exact groupOfRaw_encode raw g hg

theorem selectorShape_recovery (raw : CInt) :
    match selectorShape raw with
    | .positive value => value.cInt = raw
    | .callerGroup => cIntOfNat 0 = raw
    | .allProcesses => cIntOfNat (int32Modulus - 1) = raw
    | .processGroup value => value.cInt = raw
    | .invalid => True := by
  cases hs : selectorShape raw with
  | positive value => exact shapePositive raw value hs
  | callerGroup => exact shapeCaller raw hs
  | allProcesses => exact shapeAll raw hs
  | processGroup value => exact shapeGroup raw value hs
  | invalid => trivial


theorem decodeKill_recovery (raw : CInt) :
    (match decodeKill raw with
    | .ok value => encodeKill value = raw
    | .error (.unsupported rejected) => rejected = raw) := by
  unfold decodeKill
  cases hs : selectorShape raw with
  | positive value =>
      simpa only [hs, encodeKill] using shapePositive raw value hs
  | callerGroup =>
      simpa only [hs, encodeKill] using shapeCaller raw hs
  | allProcesses =>
      simpa only [hs, encodeKill] using shapeAll raw hs
  | processGroup value =>
      simpa only [hs, encodeKill] using shapeGroup raw value hs
  | invalid => rfl

theorem decodeWaitPid_recovery (raw : CInt) :
    (match decodeWaitPid raw with
    | .ok value => encodeWaitPid value = raw
    | .error (.unsupported rejected) => rejected = raw) := by
  unfold decodeWaitPid
  cases hs : selectorShape raw with
  | positive value =>
      simpa only [hs, encodeWaitPid] using shapePositive raw value hs
  | callerGroup =>
      simpa only [hs, encodeWaitPid] using shapeCaller raw hs
  | allProcesses =>
      simpa only [hs, encodeWaitPid] using shapeAll raw hs
  | processGroup value =>
      simpa only [hs, encodeWaitPid] using shapeGroup raw value hs
  | invalid => rfl

theorem decodeTgkill_recovery (tgid tid : CInt) :
    (match decodeTgkill tgid tid with
    | .ok value => encodeTgkill value
    | .error (.unsupported rejectedTgid rejectedTid) => (rejectedTgid, rejectedTid)) =
      (tgid, tid) := by
  cases hg : positiveOfRaw tgid with
  | none => simp [decodeTgkill, hg]
  | some g =>
      cases ht : positiveOfRaw tid with
      | none => simp [decodeTgkill, hg, ht]
      | some t =>
          simp [decodeTgkill, hg, ht]
          exact Prod.ext (positiveOfRaw_encode tgid g hg) (positiveOfRaw_encode tid t ht)

theorem decodeWaitPidResult_recovery (wnohang : Bool) (raw : CInt) :
    encodeWaitPidResult (decodeWaitPidResult wnohang raw) = raw := by
  unfold decodeWaitPidResult
  by_cases hzero : raw.unsigned = 0
  · by_cases hw : wnohang = true
    · simp [hzero, hw, encodeWaitPidResult]
      exact cIntOfNat_eq_of_unsigned raw 0 hzero
    · simp [hzero, hw, encodeWaitPidResult]
  by_cases hminus : raw.unsigned = int32Modulus - 1
  · rw [ite_eq_right hzero, ite_eq_left hminus]
    exact cIntOfNat_eq_of_unsigned raw (int32Modulus - 1) hminus
  · rw [ite_eq_right hzero, ite_eq_right hminus]
    cases hp : positiveOfRaw raw with
    | some value =>
        simp only [encodeWaitPidResult]
        exact positiveOfRaw_encode raw value hp
    | none => simp only [encodeWaitPidResult]


example : decodeKill (CInt.mk (BitVec.ofNat 32 1)) =
    .ok (.process ⟨1, by decide, by decide⟩) := by rfl
example : decodeKill (CInt.mk (BitVec.ofNat 32 0)) = .ok .callerGroup := by rfl
example : decodeKill (CInt.mk (BitVec.ofNat 32 (2 ^ 32 - 1))) = .ok .allProcesses := by rfl
example : decodeKill (CInt.mk (BitVec.ofNat 32 (2 ^ 32 - 2))) =
    .ok (.processGroup ⟨2, by decide, by decide⟩) := by rfl
example : decodeKill (CInt.mk (BitVec.ofNat 32 (2 ^ 31))) =
    .error (.unsupported (CInt.mk (BitVec.ofNat 32 (2 ^ 31)))) := by rfl
example : decodeKill (CInt.mk (BitVec.ofNat 32 (2 ^ 31 - 1))) =
    .ok (.process ⟨2 ^ 31 - 1, by decide, by decide⟩) := by rfl
example : decodeKillNative (BitVec.ofNat 64 ((1 <<< 32) ||| 1)) =
    decodeKill (CInt.mk (BitVec.ofNat 32 1)) := by rfl
example : decodeKillNative (BitVec.ofNat 64 ((1 <<< 32) ||| (2 ^ 32 - 1))) =
    decodeKill (CInt.mk (BitVec.ofNat 32 (2 ^ 32 - 1))) := by rfl
example : decodeKillNative (BitVec.ofNat 64 ((1 <<< 32) ||| (2 ^ 32 - 2))) =
    decodeKill (CInt.mk (BitVec.ofNat 32 (2 ^ 32 - 2))) := by rfl
example : decodeKillNative (BitVec.ofNat 64 ((1 <<< 32) ||| (2 ^ 31))) =
    decodeKill (CInt.mk (BitVec.ofNat 32 (2 ^ 31))) := by rfl
example : decodeKillNative (BitVec.ofNat 64 ((1 <<< 32) ||| (2 ^ 31 - 1))) =
    decodeKill (CInt.mk (BitVec.ofNat 32 (2 ^ 31 - 1))) := by rfl
example : decodeKillNative (BitVec.ofNat 64 (2 ^ 63)) =
    decodeKill (CInt.mk (BitVec.ofNat 32 0)) := by rfl
example : decodeWaitPid (CInt.mk (BitVec.ofNat 32 0)) = .ok .callerGroup := by rfl
example : decodeWaitPid (CInt.mk (BitVec.ofNat 32 (2 ^ 32 - 1))) = .ok .anyChild := by rfl
example : decodeWaitPid (CInt.mk (BitVec.ofNat 32 (2 ^ 32 - 2))) =
    .ok (.processGroup ⟨2, by decide, by decide⟩) := by rfl
example : decodeWaitPid (CInt.mk (BitVec.ofNat 32 (2 ^ 31))) =
    .error (.unsupported (CInt.mk (BitVec.ofNat 32 (2 ^ 31)))) := by rfl
example : decodeTgkill (CInt.mk (BitVec.ofNat 32 1))
    (CInt.mk (BitVec.ofNat 32 (2 ^ 31 - 1))) =
    .ok ⟨⟨1, by decide, by decide⟩, ⟨2 ^ 31 - 1, by decide, by decide⟩⟩ := by rfl
example : decodeTgkill (CInt.mk (BitVec.ofNat 32 0))
    (CInt.mk (BitVec.ofNat 32 (2 ^ 31 - 1))) =
    .error (.unsupported (CInt.mk (BitVec.ofNat 32 0))
      (CInt.mk (BitVec.ofNat 32 (2 ^ 31 - 1)))) := by rfl
example : decodeTgkill (CInt.mk (BitVec.ofNat 32 (2 ^ 31 - 1)))
    (CInt.mk (BitVec.ofNat 32 0)) =
    .error (.unsupported (CInt.mk (BitVec.ofNat 32 (2 ^ 31 - 1)))
      (CInt.mk (BitVec.ofNat 32 0))) := by rfl
example : decodeWaitPidResult true (CInt.mk (BitVec.ofNat 32 0)) = .noStatusWnohang := by rfl
example : decodeWaitPidResult false (CInt.mk (BitVec.ofNat 32 0)) =
    .unexpected (CInt.mk (BitVec.ofNat 32 0)) := by rfl
example : decodeWaitPidResult true (CInt.mk (BitVec.ofNat 32 (2 ^ 32 - 1))) = .failure := by rfl
example : decodeWaitPidResult false (CInt.mk (BitVec.ofNat 32 (2 ^ 32 - 1))) = .failure := by rfl
example : decodeWaitPidResult true (CInt.mk (BitVec.ofNat 32 7)) =
    .child ⟨7, by decide, by decide⟩ := by rfl
example : decodeWaitPidResult false (CInt.mk (BitVec.ofNat 32 7)) =
    .child ⟨7, by decide, by decide⟩ := by rfl
example : decodeWaitPidResult true (CInt.mk (BitVec.ofNat 32 (2 ^ 31))) =
    .unexpected (CInt.mk (BitVec.ofNat 32 (2 ^ 31))) := by rfl
example : decodeWaitPidResult false (CInt.mk (BitVec.ofNat 32 (2 ^ 31))) =
    .unexpected (CInt.mk (BitVec.ofNat 32 (2 ^ 31))) := by rfl

end Silmaril.Machine.Abi.Linux.Pid
