module

public import Silmaril.X86.ABI.Linux.Registers

public section

namespace Silmaril.X86.ABI.Linux.Proofs

theorem regBits_le (m : Mode) : m.regBits ≤ 64 := by cases m <;> decide

theorem width_le (s : Signature) (i : Slot) : s.width i ≤ s.mode.regBits := by
  unfold Signature.width
  generalize (s.field i).wire = w
  generalize s.mode = m
  cases w <;> cases m <;> decide

theorem slot_reg (e : Entry) (i : Slot) : e.slot? (e.reg i) = some i := by
  cases e <;> revert i <;> decide

theorem reg_ne_rax (e : Entry) (i : Slot) : e.reg i ≠ .rax := by
  cases e <;> revert i <;> decide

theorem observe_install (e : Entry) (raw : RawEntry) (st : State) :
    observe e (install e raw st) = raw := by
  cases raw with
  | mk ax xs =>
    simp [observe, install, State.read, reg_ne_rax, slot_reg]

theorem decode_encode {s : Signature} (a : Arguments s) : decode s (encode a) = a := by
  cases a with
  | mk xs =>
    unfold decode encode
    congr 1
    funext i
    rw [BitVec.setWidth_setWidth_of_le _ ((width_le s i).trans (regBits_le s.mode)),
      BitVec.setWidth_eq]

theorem decode_encodeReturn {s : Signature} (r : ReturnValue s) :
    decodeReturn s (encodeReturn r) = some r := by
  simp [decodeReturn, encodeReturn, regBits_le, r.resumes]

theorem select_sound {e : Entry} {ax : BitVec 32} {s : Signature}
    (h : select e ax = some s) : s.mode = e.mode ax ∧ s.eax = ax := by
  unfold select at h
  simpa using (Option.filter_eq_some_iff.mp h).2

theorem mode_entry (e : Entry) (ax : BitVec 32) : (e.mode ax).entry = e := by
  cases e <;> simp only [Entry.mode] <;> try rfl
  split <;> rfl

theorem dispatch_encode {s : Signature} (a : Arguments s)
    (h : select s.mode.entry s.eax = some s) :
    dispatch s.mode.entry (encode a) = .known s a := by
  have hx : (encode a).eax = s.eax := by simp [encode, RawEntry.eax]
  simp [dispatch, hx, h, decode_encode]

theorem dispatch_packet (e : Entry) (raw : RawEntry) :
    let req := dispatch e raw
    dispatch req.packet.1 req.packet.2 = req := by
  cases h : select e raw.eax with
  | none => simp [dispatch, h, Call.packet]
  | some s =>
    obtain ⟨hm, hx⟩ := select_sound h
    have hs : select s.mode.entry s.eax = some s := by
      rw [hm, mode_entry, hx]
      exact h
    have hr : dispatch e raw = .known s (decode s raw) := by simp [dispatch, h]
    rw [hr]
    exact dispatch_encode _ hs

theorem encode_decodeReturn {s : Signature} (w : Word) (r : ReturnValue s)
    (h : decodeReturn s w = some r) : encodeReturn r = (w.setWidth s.mode.regBits).setWidth 64 := by
  simp only [decodeReturn] at h
  split at h
  · injection h with hr
    subst r
    rfl
  · contradiction

theorem errno_raw (k : Errno) (m : Mode) : errno? (k.raw m) = some k.val := by
  have hk := k.property
  have hw : (k.raw m).toInt = -(k.val : Int) := by
    unfold Errno.raw
    apply BitVec.toInt_ofInt_eq_self <;> cases m <;> simp [Mode.regBits] <;> omega
  unfold errno?
  rw [hw, ite_eq_left (by omega)]
  simp

theorem errno_bounds {n : Nat} (w : BitVec n) {k : Nat} (h : errno? w = some k) :
    1 ≤ k ∧ k ≤ 4095 ∧ w.toInt = -(k : Int) := by
  unfold errno? at h
  split at h
  · injection h with hk
    omega
  · contradiction

end Silmaril.X86.ABI.Linux.Proofs
