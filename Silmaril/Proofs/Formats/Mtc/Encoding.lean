module

public import Silmaril.Formats.Mtc.Defs

/-! Byte encodings: little-endian digests, the cosignature input and proof bytes. -/

public section

set_option autoImplicit false

namespace Silmaril.Proofs.Formats.Mtc

open Silmaril.Formats.Mtc

theorem putLE_length : ∀ (width value : Nat), (putLE width value).length = width
  | 0, _ => rfl
  | width + 1, value => by simp [putLE, putLE_length width]

theorem leNat_putLE : ∀ (width value : Nat), leNat (putLE width value) = value % 256 ^ width
  | 0, value => by simp [putLE, leNat, Nat.mod_one]
  | width + 1, value => by
    simp only [putLE, leNat, UInt8.toNat_ofNat', leNat_putLE width, Nat.reducePow]
    rw [Nat.pow_succ, Nat.mul_comm (256 ^ width) 256, Nat.mod_mul]

theorem leNat_lt : ∀ bytes : Bytes, leNat bytes < 256 ^ bytes.length
  | [] => by simp [leNat]
  | byte :: rest => by
    have := leNat_lt rest
    have := byte.toNat_lt
    simp only [leNat, List.length_cons, Nat.pow_succ]
    omega

theorem putLE_leNat : ∀ bytes : Bytes, putLE bytes.length (leNat bytes) = bytes
  | [] => rfl
  | byte :: rest => by
    have := byte.toNat_lt
    simp only [List.length_cons, putLE, leNat, List.cons.injEq]
    constructor
    · apply UInt8.toNat_inj.mp
      simp only [UInt8.toNat_ofNat', Nat.reducePow]
      omega
    · rw [show (byte.toNat + 256 * leNat rest) / 256 = leNat rest by omega]
      exact putLE_leNat rest

theorem putLE_inj {width a b : Nat} (ha : a < 256 ^ width) (hb : b < 256 ^ width)
    (same : putLE width a = putLE width b) : a = b := by
  have := congrArg leNat same
  rwa [leNat_putLE, leNat_putLE, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

theorem toBitVecLE_ofBitVecLE (value : BitVec 256) : (Digest.ofBitVecLE value).toBitVecLE = value := by
  apply BitVec.eq_of_toNat_eq
  simp only [Digest.toBitVecLE, Digest.ofBitVecLE, Vector.toList_mk,
    leNat_putLE, BitVec.toNat_ofNat]
  have := value.isLt
  have pow : (256 : Nat) ^ 32 = 2 ^ 256 := rfl
  rw [pow, Nat.mod_eq_of_lt this, Nat.mod_eq_of_lt this]

theorem ofBitVecLE_toBitVecLE (digest : Digest) : Digest.ofBitVecLE digest.toBitVecLE = digest := by
  apply Vector.toList_inj.mp
  have lt := leNat_lt digest.toList
  simp only [Vector.length_toList] at lt
  have pow : (256 : Nat) ^ 32 = 2 ^ 256 := rfl
  rw [pow] at lt
  simp only [Digest.ofBitVecLE, Digest.toBitVecLE, Vector.toList_mk,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt]
  simpa using putLE_leNat digest.toList

/-! ## Cosignature input -/

theorem putU64_length (value : Nat) : (putU64 value).length = 8 := by
  simp [putU64, putLE_length]

theorem putU64_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (same : putU64 a = putU64 b) :
    a = b :=
  putLE_inj (by simpa using ha) (by simpa using hb) (List.reverse_inj.mp same)

theorem putTrustAnchorId_inj {id id' : Bytes} {rest rest' : Bytes} (ok : TrustAnchorIdOk id)
    (ok' : TrustAnchorIdOk id') (same : putTrustAnchorId id ++ rest = putTrustAnchorId id' ++ rest') :
    id = id' ∧ rest = rest' := by
  simp only [putTrustAnchorId, List.cons_append, List.cons.injEq] at same
  obtain ⟨lengths, same⟩ := same
  have : id.length = id'.length := by
    have := congrArg UInt8.toNat lengths
    simp only [UInt8.toNat_ofNat', Nat.reducePow] at this
    rwa [Nat.mod_eq_of_lt ok.2, Nat.mod_eq_of_lt ok'.2] at this
  exact List.append_inj same this

theorem signatureInput_inj {cosigner cosigner' : Bytes} {subtree subtree' : SignedSubtree}
    (ok : TrustAnchorIdOk cosigner) (ok' : TrustAnchorIdOk cosigner')
    (fits : subtree.Encodable) (fits' : subtree'.Encodable)
    (same : signatureInput cosigner subtree = signatureInput cosigner' subtree') :
    cosigner = cosigner' ∧ subtree = subtree' := by
  obtain ⟨logId, start, stop, hash⟩ := subtree
  obtain ⟨logId', start', stop', hash'⟩ := subtree'
  obtain ⟨okLog, startFits, stopFits⟩ := fits
  obtain ⟨okLog', startFits', stopFits'⟩ := fits'
  simp only [signatureInput, SignedSubtree.encode, List.append_assoc, List.append_cancel_left_eq]
    at same
  obtain ⟨rfl, same₁⟩ := putTrustAnchorId_inj ok ok' same
  obtain ⟨rfl, same₂⟩ := putTrustAnchorId_inj (rest := putU64 start ++ (putU64 stop ++ hash.toList))
    (rest' := putU64 start' ++ (putU64 stop' ++ hash'.toList)) okLog okLog' same₁
  obtain ⟨starts, same₃⟩ := List.append_inj same₂ (by simp [putU64_length])
  obtain ⟨stops, hashes⟩ := List.append_inj same₃ (by simp [putU64_length])
  obtain rfl := putU64_inj startFits startFits' starts
  obtain rfl := putU64_inj stopFits stopFits' stops
  obtain rfl := Vector.toList_inj.mp hashes
  exact ⟨rfl, rfl⟩

theorem signatureInput_ne_emptyInput (cosigner : Bytes) (subtree : SignedSubtree) :
    signatureInput cosigner subtree ≠ emptyInput := by
  simp [signatureInput, subtreeLabel, emptyInput]

theorem signatureInput_ne_leafInput (cosigner : Bytes) (subtree : SignedSubtree) (entry : Bytes) :
    signatureInput cosigner subtree ≠ leafInput entry := by
  simp [signatureInput, subtreeLabel, leafInput]

theorem signatureInput_ne_nodeInput (cosigner : Bytes) (subtree : SignedSubtree)
    (left right : Digest) : signatureInput cosigner subtree ≠ nodeInput left right := by
  simp [signatureInput, subtreeLabel, nodeInput]

/-! ## Proof bytes -/

theorem ofBytes_toList (digest : Digest) : Digest.ofBytes digest.toList = digest := by
  apply Vector.toList_inj.mp
  simp [Digest.ofBytes]

theorem ofBytes_toList_of_length {bytes : Bytes} (length : bytes.length = 32) :
    (Digest.ofBytes bytes).toList = bytes := by
  simp [Digest.ofBytes, List.take_append_of_le_length (Nat.le_of_eq length.symm),
    List.take_of_length_le (Nat.le_of_eq length)]

theorem encodeHashes_cons (digest : Digest) (hashes : List Digest) :
    encodeHashes (digest :: hashes) = digest.toList ++ encodeHashes hashes := by
  simp [encodeHashes]

theorem encodeHashes_length (hashes : List Digest) : (encodeHashes hashes).length = 32 * hashes.length := by
  induction hashes with
  | nil => rfl
  | cons digest hashes ih => simp [encodeHashes_cons, ih]; omega

theorem takeHashes_encodeHashes (hashes : List Digest) :
    takeHashes hashes.length (encodeHashes hashes) = hashes := by
  induction hashes with
  | nil => rfl
  | cons digest hashes ih =>
    simp only [List.length_cons, takeHashes, encodeHashes_cons]
    rw [List.take_left' (by simp), List.drop_left' (by simp), ofBytes_toList, ih]

theorem encodeHashes_takeHashes : ∀ (count : Nat) (bytes : Bytes), bytes.length = 32 * count →
    encodeHashes (takeHashes count bytes) = bytes
  | 0, bytes, length => by simp at length; simp [length, takeHashes, encodeHashes]
  | count + 1, bytes, length => by
    rw [takeHashes, encodeHashes_cons, ofBytes_toList_of_length (by simp; omega),
      encodeHashes_takeHashes count _ (by simp; omega), List.take_append_drop]

theorem decodeHashes_encodeHashes (hashes : List Digest) :
    decodeHashes (encodeHashes hashes) = some hashes := by
  simp [decodeHashes, encodeHashes_length, takeHashes_encodeHashes]

theorem encodeHashes_of_decodeHashes {bytes : Bytes} {hashes : List Digest}
    (decoded : decodeHashes bytes = some hashes) : encodeHashes hashes = bytes := by
  unfold decodeHashes at decoded
  split at decoded
  · cases decoded
    exact encodeHashes_takeHashes _ _ (by omega)
  · cases decoded

end Silmaril.Proofs.Formats.Mtc
