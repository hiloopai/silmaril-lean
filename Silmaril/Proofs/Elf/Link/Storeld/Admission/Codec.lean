module

public import Silmaril.Elf.Link.Storeld.Admission.Codec.Defs
public import Silmaril.Elf.Link.Storeld.Admission.Kairos.Thms
public import Silmaril.Elf.Link.Storeld.Admission.Chronos.Thms
public import Silmaril.Elf.Link.Storeld.Admission.Wire.Thms

@[expose] public section
set_option autoImplicit false

namespace Silmaril.Proofs.Elf.Link.Storeld.Admission.Codec

open Silmaril.Formats
open Silmaril.Elf.Link
open Silmaril.Elf.Link.Storeld
open Silmaril.Elf.Link.Storeld.Admission
open Silmaril.Elf.Link.Storeld.Admission.Codec

/-! ## Fields: decoding the encoding -/

theorem bytes_put {n : Nat} {b : Mtc.Bytes} (len : b.length = n) (rest : Mtc.Bytes) :
    (Codec.bytes n).run (b ++ rest) = some (b, rest) := by
  subst len
  simp [Codec.bytes, StateT.run]

theorem u64_put {v : Nat} (fits : v < 2 ^ 64) (rest : Mtc.Bytes) :
    u64.run (Mtc.putU64 v ++ rest) = some (v, rest) := by
  have len := Wire.putU64_length v
  simp [u64, StateT.run, len, List.take_left' len, List.drop_left' len, Wire.getU64_putU64 fits]

theorem digest_put (d : Mtc.Digest) (rest : Mtc.Bytes) :
    digest.run (d.toList ++ rest) = some (d, rest) := by
  have len : d.toList.length = 32 := by simp
  simp [digest, StateT.run, List.take_left' len, List.drop_left' len, Wire.ofBytes_toList]

theorem magic_put (m rest : Mtc.Bytes) : (magic m).run (m ++ rest) = some ((), rest) := by
  simp [magic, StateT.run]

theorem many_put {α : Type} {item : Decoder α} {put : α → Mtc.Bytes} {xs : List α}
    (each : ∀ x ∈ xs, ∀ rest, item.run (put x ++ rest) = some (x, rest)) (rest : Mtc.Bytes) :
    (many item xs.length).run (xs.flatMap put ++ rest) = some (xs, rest) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := each x (by simp) (xs.flatMap put ++ rest)
    have hxs := ih (fun y hy => each y (by simp [hy]))
    simp only [List.length_cons, List.flatMap_cons, List.append_assoc, many, StateT.run_bind] at hx hxs ⊢
    simp [hx, hxs]

theorem list_put {α : Type} {item : Decoder α} {put : α → Mtc.Bytes} {xs : List α}
    (len : xs.length < 2 ^ 64) (each : ∀ x ∈ xs, ∀ rest, item.run (put x ++ rest) = some (x, rest))
    (rest : Mtc.Bytes) : (list item).run (putList put xs ++ rest) = some (xs, rest) := by
  simp only [list, putList, List.append_assoc, StateT.run_bind, u64_put len]
  simp [many_put each]

theorem optDigest_put (o : Option Mtc.Digest) (rest : Mtc.Bytes) :
    optDigest.run (putOptDigest o ++ rest) = some (o, rest) := by
  cases o with
  | none => simp [optDigest, putOptDigest, StateT.run]
  | some d =>
    have := digest_put d rest
    simp only [StateT.run] at this
    simp [optDigest, putOptDigest, StateT.run, this]

theorem whole_of {α : Type} {decoder : Decoder α} {bs : Mtc.Bytes} {a : α}
    (h : decoder.run bs = some (a, [])) : whole decoder bs = some a := by
  simp [whole, h]

/-! ## Records: decoding the encoding -/

theorem kairos_landmark_put {lm : Kairos.Landmark} (fits : lm.Encodable) (rest : Mtc.Bytes) :
    Kairos.Landmark.decoder.run (lm.encode ++ rest) = some (lm, rest) := by
  obtain ⟨⟨start, stop⟩, root⟩ := lm
  simp [Kairos.Landmark.decoder, Kairos.Landmark.encode, List.append_assoc, u64_put fits.1,
    u64_put fits.2, digest_put]

theorem chronos_landmark_put {lm : Chronos.Landmark} (fits : lm.Encodable) (rest : Mtc.Bytes) :
    Chronos.Landmark.decoder.run (lm.encode ++ rest) = some (lm, rest) := by
  obtain ⟨⟨start, stop⟩, root, issuedAt⟩ := lm
  simp [Chronos.Landmark.decoder, Chronos.Landmark.encode, List.append_assoc, u64_put fits.1,
    u64_put fits.2.1, u64_put fits.2.2, digest_put]

theorem revokedRange_put {range : Chronos.RevokedRange} (fits : range.Encodable) (rest : Mtc.Bytes) :
    Chronos.RevokedRange.decoder.run (range.encode ++ rest) = some (range, rest) := by
  obtain ⟨start, stop⟩ := range
  simp [Chronos.RevokedRange.decoder, Chronos.RevokedRange.encode, List.append_assoc,
    u64_put fits.1, u64_put fits.2]

theorem kairos_store_put {store : Kairos.TrustStore} (fits : store.Encodable) (rest : Mtc.Bytes) :
    Kairos.TrustStore.decoder.run (store.encode ++ rest) = some (store, rest) := by
  obtain ⟨landmarks, retired, claim⟩ := store
  obtain ⟨n, each, m, epochs⟩ := fits
  simp [Kairos.TrustStore.decoder, Kairos.TrustStore.encode, List.append_assoc, magic_put,
    list_put n (fun lm mem rest => kairos_landmark_put (each lm mem) rest),
    list_put m (fun e mem rest => u64_put (epochs e mem) rest), optDigest_put]

theorem chronos_store_put {store : Chronos.TrustStore} (fits : store.Encodable) (rest : Mtc.Bytes) :
    Chronos.TrustStore.decoder.run (store.encode ++ rest) = some (store, rest) := by
  obtain ⟨landmarks, minimum, revoked, maxAge, policy⟩ := store
  obtain ⟨hmin, hage, n, each, m, ranges⟩ := fits
  simp [Chronos.TrustStore.decoder, Chronos.TrustStore.encode, List.append_assoc, magic_put,
    u64_put hmin, u64_put hage,
    list_put n (fun lm mem rest => chronos_landmark_put (each lm mem) rest),
    list_put m (fun r mem rest => revokedRange_put (ranges r mem) rest), optDigest_put]

theorem kairos_entry_put {entry : Kairos.Entry} (fits : entry.Encodable) (rest : Mtc.Bytes) :
    Kairos.Entry.decoder.run (entry.encode ++ rest) = some (entry, rest) := by
  simp only [Kairos.Entry.decoder, StateT.run_bind, bytes_put (Kairos.Entry.encode_length entry)]
  simp [ofOption, StateT.run, Kairos.Entry.decode_encode fits]

theorem chronos_entry_put {entry : Chronos.Entry} (fits : entry.Encodable) (rest : Mtc.Bytes) :
    Chronos.Entry.decoder.run (entry.encode ++ rest) = some (entry, rest) := by
  simp only [Chronos.Entry.decoder, StateT.run_bind, bytes_put (Chronos.Entry.encode_length entry)]
  simp [ofOption, StateT.run, Chronos.Entry.decode_encode fits]

theorem digests_put {ds : List Mtc.Digest} (len : ds.length < 2 ^ 64) (rest : Mtc.Bytes) :
    (list digest).run (putDigests ds ++ rest) = some (ds, rest) :=
  list_put len (fun d _ rest => digest_put d rest) rest

theorem kairos_witness_put {w : Kairos.Witness} (fits : w.Encodable) (rest : Mtc.Bytes) :
    Kairos.Witness.decoder.run (w.encode ++ rest) = some (w, rest) := by
  obtain ⟨landmarkIdx, leafIndex, entry, proof⟩ := w
  obtain ⟨fe, fl, fi, fp⟩ := fits
  simp [Kairos.Witness.decoder, Kairos.Witness.encode, List.append_assoc, kairos_entry_put fe,
    u64_put fl, u64_put fi, digests_put fp]

theorem chronos_witness_put {w : Chronos.Witness} (fits : w.Encodable) (rest : Mtc.Bytes) :
    Chronos.Witness.decoder.run (w.encode ++ rest) = some (w, rest) := by
  obtain ⟨landmarkIdx, leafIndex, entry, proof⟩ := w
  obtain ⟨fe, fl, fi, fp⟩ := fits
  simp [Chronos.Witness.decoder, Chronos.Witness.encode, List.append_assoc, chronos_entry_put fe,
    u64_put fl, u64_put fi, digests_put fp]

theorem kairos_store_decode_encode {store : Kairos.TrustStore} (fits : store.Encodable) :
    Kairos.TrustStore.decode store.encode = some store :=
  whole_of (by simpa using kairos_store_put fits [])

theorem chronos_store_decode_encode {store : Chronos.TrustStore} (fits : store.Encodable) :
    Chronos.TrustStore.decode store.encode = some store :=
  whole_of (by simpa using chronos_store_put fits [])

theorem kairos_witness_decode_encode {w : Kairos.Witness} (fits : w.Encodable) :
    Kairos.Witness.decode w.encode = some w :=
  whole_of (by simpa using kairos_witness_put fits [])

theorem chronos_witness_decode_encode {w : Chronos.Witness} (fits : w.Encodable) :
    Chronos.Witness.decode w.encode = some w :=
  whole_of (by simpa using chronos_witness_put fits [])

/-! ## Fields: every decoded prefix is an encoding -/

theorem run_bind_eq_some {α β : Type} {x : Decoder α} {f : α → Decoder β} {bs : Mtc.Bytes}
    {r : β × Mtc.Bytes} :
    (x >>= f).run bs = some r ↔ ∃ a rest, x.run bs = some (a, rest) ∧ (f a).run rest = some r := by
  simp only [StateT.run_bind]
  cases h : x.run bs with
  | none => simp
  | some p => obtain ⟨a, rest⟩ := p; simp

theorem run_pure_eq_some {α : Type} {a b : α} {bs rest : Mtc.Bytes} :
    (pure a : Decoder α).run bs = some (b, rest) ↔ a = b ∧ bs = rest := by
  simp

theorem ofOption_spec {α : Type} {o : Option α} {a : α} {bs rest : Mtc.Bytes}
    (h : (ofOption o).run bs = some (a, rest)) : o = some a ∧ bs = rest := by
  cases o <;> simp_all [ofOption, StateT.run]

theorem leNat_lt (b : Mtc.Bytes) : Mtc.leNat b < 256 ^ b.length := by
  induction b with
  | nil => simp [Mtc.leNat]
  | cons x b ih =>
    have hx : x.toNat < 256 := x.toNat_lt
    simp only [Mtc.leNat, List.length_cons, Nat.pow_succ]
    generalize 256 ^ b.length = P at ih ⊢
    omega

theorem putLE_leNat (b : Mtc.Bytes) : Mtc.putLE b.length (Mtc.leNat b) = b := by
  induction b with
  | nil => rfl
  | cons x b ih =>
    have hx : x.toNat < 256 := x.toNat_lt
    have h1 : (x.toNat + 256 * Mtc.leNat b) / 256 = Mtc.leNat b := by omega
    have h2 : UInt8.ofNat (x.toNat + 256 * Mtc.leNat b) = x := by
      apply UInt8.toNat_inj.mp
      simp
    simp only [List.length_cons, Mtc.putLE, Mtc.leNat, h1, h2, ih]

theorem putU64_getU64 {b : Mtc.Bytes} (len : b.length = 8) : Mtc.putU64 (Wire.getU64 b) = b := by
  have := putLE_leNat b.reverse
  rw [List.length_reverse, len] at this
  simp [Mtc.putU64, Wire.getU64, this]

theorem getU64_lt (b : Mtc.Bytes) (len : b.length = 8) : Wire.getU64 b < 2 ^ 64 := by
  have := leNat_lt b.reverse
  rw [List.length_reverse, len] at this
  simpa [Wire.getU64] using this

theorem ofBytes_toList_of_length {b : Mtc.Bytes} (len : b.length = 32) :
    (Mtc.Digest.ofBytes b).toList = b := by
  simp [Mtc.Digest.ofBytes, List.take_left' len]

theorem bytes_spec {n : Nat} {bs b rest : Mtc.Bytes} (h : (Codec.bytes n).run bs = some (b, rest)) :
    b ++ rest = bs ∧ b.length = n := by
  simp only [Codec.bytes, StateT.run] at h
  split_ifs at h with hn
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨List.take_append_drop n bs, List.length_take_of_le hn⟩

theorem u64_spec {bs rest : Mtc.Bytes} {v : Nat} (h : u64.run bs = some (v, rest)) :
    Mtc.putU64 v ++ rest = bs ∧ v < 2 ^ 64 := by
  simp only [u64, StateT.run] at h
  split_ifs at h with hn
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have len : (bs.take 8).length = 8 := List.length_take_of_le hn
  exact ⟨by rw [putU64_getU64 len, List.take_append_drop], getU64_lt _ len⟩

theorem digest_spec {bs rest : Mtc.Bytes} {d : Mtc.Digest} (h : digest.run bs = some (d, rest)) :
    d.toList ++ rest = bs := by
  simp only [digest, StateT.run] at h
  split_ifs at h with hn
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rw [ofBytes_toList_of_length (List.length_take_of_le hn), List.take_append_drop]

theorem magic_spec {m bs rest : Mtc.Bytes} {u : Unit} (h : (magic m).run bs = some (u, rest)) :
    m ++ rest = bs := by
  simp only [magic, StateT.run] at h
  split_ifs at h with hm
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl⟩ := h
  calc m ++ bs.drop m.length = bs.take m.length ++ bs.drop m.length := by rw [hm]
    _ = bs := List.take_append_drop _ _

theorem many_spec {α : Type} {item : Decoder α} {put : α → Mtc.Bytes} {P : α → Prop}
    (each : ∀ {bs rest : Mtc.Bytes} {x : α}, item.run bs = some (x, rest) → put x ++ rest = bs ∧ P x) :
    ∀ {n : Nat} {bs rest : Mtc.Bytes} {xs : List α}, (many item n).run bs = some (xs, rest) →
      xs.flatMap put ++ rest = bs ∧ xs.length = n ∧ ∀ x ∈ xs, P x
  | 0, bs, rest, xs, h => by
    simp only [many, run_pure_eq_some] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | n + 1, bs, rest, xs, h => by
    simp only [many] at h
    obtain ⟨a, r1, ha, h⟩ := run_bind_eq_some.mp h
    obtain ⟨as, r2, has, h⟩ := run_bind_eq_some.mp h
    obtain ⟨rfl, rfl⟩ := run_pure_eq_some.mp h
    obtain ⟨ea, pa⟩ := each ha
    obtain ⟨eas, las, pas⟩ := many_spec each has
    refine ⟨?_, by simp [las], ?_⟩
    · simp [List.append_assoc, eas, ea]
    · intro x mem
      simp only [List.mem_cons] at mem
      rcases mem with rfl | mem
      · exact pa
      · exact pas x mem

theorem list_spec {α : Type} {item : Decoder α} {put : α → Mtc.Bytes} {P : α → Prop}
    (each : ∀ {bs rest : Mtc.Bytes} {x : α}, item.run bs = some (x, rest) → put x ++ rest = bs ∧ P x)
    {bs rest : Mtc.Bytes} {xs : List α} (h : (list item).run bs = some (xs, rest)) :
    putList put xs ++ rest = bs ∧ xs.length < 2 ^ 64 ∧ ∀ x ∈ xs, P x := by
  simp only [list] at h
  obtain ⟨n, r1, hn, h⟩ := run_bind_eq_some.mp h
  obtain ⟨en, ln⟩ := u64_spec hn
  obtain ⟨exs, lxs, pxs⟩ := many_spec each h
  subst lxs
  exact ⟨by simp [putList, List.append_assoc, exs, en], ln, pxs⟩

theorem optDigest_spec {bs rest : Mtc.Bytes} {o : Option Mtc.Digest}
    (h : optDigest.run bs = some (o, rest)) : putOptDigest o ++ rest = bs := by
  simp only [optDigest, StateT.run] at h
  split at h
  · cases h
  · rename_i flag tail
    split_ifs at h with h0 h1
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [putOptDigest, h0]
    · cases hd : digest.run tail with
      | none => simp [StateT.run] at hd; simp [hd] at h
      | some p =>
        obtain ⟨d, r⟩ := p
        simp only [StateT.run] at hd
        simp only [hd, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have := digest_spec (bs := tail) (by simpa [StateT.run] using hd)
        simp [putOptDigest, h1, this]

theorem whole_spec {α : Type} {decoder : Decoder α} {bs : Mtc.Bytes} {a : α}
    (h : whole decoder bs = some a) : decoder.run bs = some (a, []) := by
  simp only [whole] at h
  split at h
  · rename_i a' heq
    cases h
    exact heq
  · cases h

/-! ## Records: every decoded file is an encoding -/

theorem putRoot_getRoot {b : Mtc.Bytes} (len : b.length = 32) : Wire.putRoot (Wire.getRoot b) = b := by
  have lt : Mtc.leNat b < 2 ^ 256 := by
    have := leNat_lt b
    rw [len] at this
    simpa using this
  have pl := putLE_leNat b
  rw [len] at pl
  simp [Wire.putRoot, Wire.getRoot, Mtc.Digest.toBitVecLE, Mtc.Digest.ofBitVecLE,
    ofBytes_toList_of_length len]
  rw [Nat.mod_eq_of_lt (by simpa using lt), pl]

theorem take_field (b : Mtc.Bytes) (s w : Nat) : b.take s ++ Wire.field b s w = b.take (s + w) := by
  simp [Wire.field, List.take_add]

theorem field_length {b : Mtc.Bytes} {s w : Nat} (fits : s + w ≤ b.length) :
    (Wire.field b s w).length = w := by
  simp [Wire.field]
  omega

theorem kairos_entry_decode_spec {b : Mtc.Bytes} {e : Kairos.Entry}
    (h : Kairos.Entry.decode b = some e) : e.encode = b ∧ e.Encodable := by
  simp only [Kairos.Entry.decode] at h
  split_ifs at h with hb
  obtain ⟨len, tag⟩ := hb
  cases h
  have f1 : (Wire.field b 8 32).length = 32 := field_length (by omega)
  have f2 : (Wire.field b 40 32).length = 32 := field_length (by omega)
  have f3 : (Wire.field b 72 32).length = 32 := field_length (by omega)
  have f4 : (Wire.field b 104 8).length = 8 := field_length (by omega)
  refine ⟨?_, getU64_lt _ f4⟩
  simp only [Kairos.Entry.encode, putRoot_getRoot f1, ofBytes_toList_of_length f2,
    ofBytes_toList_of_length f3, putU64_getU64 f4]
  rw [← tag]
  simp only [take_field, Nat.reduceAdd]
  exact List.take_of_length_le (by omega)

theorem chronos_entry_decode_spec {b : Mtc.Bytes} {e : Chronos.Entry}
    (h : Chronos.Entry.decode b = some e) : e.encode = b ∧ e.Encodable := by
  simp only [Chronos.Entry.decode] at h
  split_ifs at h with hb
  obtain ⟨len, tag⟩ := hb
  cases h
  have f1 : (Wire.field b 8 32).length = 32 := field_length (by omega)
  have f2 : (Wire.field b 40 32).length = 32 := field_length (by omega)
  have f3 : (Wire.field b 72 8).length = 8 := field_length (by omega)
  have f4 : (Wire.field b 80 8).length = 8 := field_length (by omega)
  refine ⟨?_, getU64_lt _ f3, getU64_lt _ f4⟩
  simp only [Chronos.Entry.encode, putRoot_getRoot f1, ofBytes_toList_of_length f2,
    putU64_getU64 f3, putU64_getU64 f4]
  rw [← tag]
  simp only [take_field, Nat.reduceAdd]
  exact List.take_of_length_le (by omega)

theorem kairos_landmark_spec {bs rest : Mtc.Bytes} {lm : Kairos.Landmark}
    (h : Kairos.Landmark.decoder.run bs = some (lm, rest)) : lm.encode ++ rest = bs ∧ lm.Encodable := by
  simp only [Kairos.Landmark.decoder] at h
  obtain ⟨start, r1, h1, h⟩ := run_bind_eq_some.mp h
  obtain ⟨stop, r2, h2, h⟩ := run_bind_eq_some.mp h
  obtain ⟨root, r3, h3, h⟩ := run_bind_eq_some.mp h
  obtain ⟨rfl, rfl⟩ := run_pure_eq_some.mp h
  obtain ⟨e1, l1⟩ := u64_spec h1
  obtain ⟨e2, l2⟩ := u64_spec h2
  have e3 := digest_spec h3
  subst e1 e2 e3
  exact ⟨by simp [Kairos.Landmark.encode, List.append_assoc], l1, l2⟩

theorem chronos_landmark_spec {bs rest : Mtc.Bytes} {lm : Chronos.Landmark}
    (h : Chronos.Landmark.decoder.run bs = some (lm, rest)) : lm.encode ++ rest = bs ∧ lm.Encodable := by
  simp only [Chronos.Landmark.decoder] at h
  obtain ⟨start, r1, h1, h⟩ := run_bind_eq_some.mp h
  obtain ⟨stop, r2, h2, h⟩ := run_bind_eq_some.mp h
  obtain ⟨issuedAt, r3, h3, h⟩ := run_bind_eq_some.mp h
  obtain ⟨root, r4, h4, h⟩ := run_bind_eq_some.mp h
  obtain ⟨rfl, rfl⟩ := run_pure_eq_some.mp h
  obtain ⟨e1, l1⟩ := u64_spec h1
  obtain ⟨e2, l2⟩ := u64_spec h2
  obtain ⟨e3, l3⟩ := u64_spec h3
  have e4 := digest_spec h4
  subst e1 e2 e3 e4
  exact ⟨by simp [Chronos.Landmark.encode, List.append_assoc], l1, l2, l3⟩

theorem revokedRange_spec {bs rest : Mtc.Bytes} {range : Chronos.RevokedRange}
    (h : Chronos.RevokedRange.decoder.run bs = some (range, rest)) :
    range.encode ++ rest = bs ∧ range.Encodable := by
  simp only [Chronos.RevokedRange.decoder] at h
  obtain ⟨start, r1, h1, h⟩ := run_bind_eq_some.mp h
  obtain ⟨stop, r2, h2, h⟩ := run_bind_eq_some.mp h
  obtain ⟨rfl, rfl⟩ := run_pure_eq_some.mp h
  obtain ⟨e1, l1⟩ := u64_spec h1
  obtain ⟨e2, l2⟩ := u64_spec h2
  subst e1 e2
  exact ⟨by simp [Chronos.RevokedRange.encode, List.append_assoc], l1, l2⟩

theorem kairos_store_spec {bs rest : Mtc.Bytes} {store : Kairos.TrustStore}
    (h : Kairos.TrustStore.decoder.run bs = some (store, rest)) :
    store.encode ++ rest = bs ∧ store.Encodable := by
  simp only [Kairos.TrustStore.decoder] at h
  obtain ⟨u, r1, h1, h⟩ := run_bind_eq_some.mp h
  obtain ⟨landmarks, r2, h2, h⟩ := run_bind_eq_some.mp h
  obtain ⟨retired, r3, h3, h⟩ := run_bind_eq_some.mp h
  obtain ⟨claim, r4, h4, h⟩ := run_bind_eq_some.mp h
  obtain ⟨rfl, rfl⟩ := run_pure_eq_some.mp h
  have e1 := magic_spec h1
  obtain ⟨e2, n2, p2⟩ := list_spec kairos_landmark_spec h2
  obtain ⟨e3, n3, p3⟩ := list_spec (put := Mtc.putU64) (P := fun e => e < 2 ^ 64) u64_spec h3
  have e4 := optDigest_spec h4
  subst e1 e2 e3 e4
  exact ⟨by simp [Kairos.TrustStore.encode, List.append_assoc], n2, p2, n3, p3⟩

theorem chronos_store_spec {bs rest : Mtc.Bytes} {store : Chronos.TrustStore}
    (h : Chronos.TrustStore.decoder.run bs = some (store, rest)) :
    store.encode ++ rest = bs ∧ store.Encodable := by
  simp only [Chronos.TrustStore.decoder] at h
  obtain ⟨u, r1, h1, h⟩ := run_bind_eq_some.mp h
  obtain ⟨minimum, r2, h2, h⟩ := run_bind_eq_some.mp h
  obtain ⟨maxAge, r3, h3, h⟩ := run_bind_eq_some.mp h
  obtain ⟨landmarks, r4, h4, h⟩ := run_bind_eq_some.mp h
  obtain ⟨revoked, r5, h5, h⟩ := run_bind_eq_some.mp h
  obtain ⟨policy, r6, h6, h⟩ := run_bind_eq_some.mp h
  obtain ⟨rfl, rfl⟩ := run_pure_eq_some.mp h
  have e1 := magic_spec h1
  obtain ⟨e2, l2⟩ := u64_spec h2
  obtain ⟨e3, l3⟩ := u64_spec h3
  obtain ⟨e4, n4, p4⟩ := list_spec chronos_landmark_spec h4
  obtain ⟨e5, n5, p5⟩ := list_spec revokedRange_spec h5
  have e6 := optDigest_spec h6
  subst e1 e2 e3 e4 e5 e6
  exact ⟨by simp [Chronos.TrustStore.encode, List.append_assoc], l2, l3, n4, p4, n5, p5⟩

theorem kairos_entry_spec {bs rest : Mtc.Bytes} {e : Kairos.Entry}
    (h : Kairos.Entry.decoder.run bs = some (e, rest)) : e.encode ++ rest = bs ∧ e.Encodable := by
  simp only [Kairos.Entry.decoder] at h
  obtain ⟨leaf, r1, h1, h⟩ := run_bind_eq_some.mp h
  obtain ⟨hd, rfl⟩ := ofOption_spec h
  obtain ⟨eb, -⟩ := bytes_spec h1
  obtain ⟨ee, fe⟩ := kairos_entry_decode_spec hd
  exact ⟨by rw [ee, eb], fe⟩

theorem chronos_entry_spec {bs rest : Mtc.Bytes} {e : Chronos.Entry}
    (h : Chronos.Entry.decoder.run bs = some (e, rest)) : e.encode ++ rest = bs ∧ e.Encodable := by
  simp only [Chronos.Entry.decoder] at h
  obtain ⟨leaf, r1, h1, h⟩ := run_bind_eq_some.mp h
  obtain ⟨hd, rfl⟩ := ofOption_spec h
  obtain ⟨eb, -⟩ := bytes_spec h1
  obtain ⟨ee, fe⟩ := chronos_entry_decode_spec hd
  exact ⟨by rw [ee, eb], fe⟩

theorem digests_spec {bs rest : Mtc.Bytes} {ds : List Mtc.Digest}
    (h : (list digest).run bs = some (ds, rest)) : putDigests ds ++ rest = bs ∧ ds.length < 2 ^ 64 := by
  obtain ⟨e, n, -⟩ := list_spec (put := Vector.toList) (P := fun _ => True)
    (fun h => ⟨digest_spec h, trivial⟩) h
  exact ⟨e, n⟩

theorem kairos_witness_spec {bs rest : Mtc.Bytes} {w : Kairos.Witness}
    (h : Kairos.Witness.decoder.run bs = some (w, rest)) : w.encode ++ rest = bs ∧ w.Encodable := by
  simp only [Kairos.Witness.decoder] at h
  obtain ⟨entry, r1, h1, h⟩ := run_bind_eq_some.mp h
  obtain ⟨landmarkIdx, r2, h2, h⟩ := run_bind_eq_some.mp h
  obtain ⟨leafIndex, r3, h3, h⟩ := run_bind_eq_some.mp h
  obtain ⟨proof, r4, h4, h⟩ := run_bind_eq_some.mp h
  obtain ⟨rfl, rfl⟩ := run_pure_eq_some.mp h
  obtain ⟨e1, f1⟩ := kairos_entry_spec h1
  obtain ⟨e2, l2⟩ := u64_spec h2
  obtain ⟨e3, l3⟩ := u64_spec h3
  obtain ⟨e4, l4⟩ := digests_spec h4
  subst e1 e2 e3 e4
  exact ⟨by simp [Kairos.Witness.encode, List.append_assoc], f1, l2, l3, l4⟩

theorem chronos_witness_spec {bs rest : Mtc.Bytes} {w : Chronos.Witness}
    (h : Chronos.Witness.decoder.run bs = some (w, rest)) : w.encode ++ rest = bs ∧ w.Encodable := by
  simp only [Chronos.Witness.decoder] at h
  obtain ⟨entry, r1, h1, h⟩ := run_bind_eq_some.mp h
  obtain ⟨landmarkIdx, r2, h2, h⟩ := run_bind_eq_some.mp h
  obtain ⟨leafIndex, r3, h3, h⟩ := run_bind_eq_some.mp h
  obtain ⟨proof, r4, h4, h⟩ := run_bind_eq_some.mp h
  obtain ⟨rfl, rfl⟩ := run_pure_eq_some.mp h
  obtain ⟨e1, f1⟩ := chronos_entry_spec h1
  obtain ⟨e2, l2⟩ := u64_spec h2
  obtain ⟨e3, l3⟩ := u64_spec h3
  obtain ⟨e4, l4⟩ := digests_spec h4
  subst e1 e2 e3 e4
  exact ⟨by simp [Chronos.Witness.encode, List.append_assoc], f1, l2, l3, l4⟩

theorem kairos_store_encode_decode {bytes : Mtc.Bytes} {store : Kairos.TrustStore}
    (decoded : Kairos.TrustStore.decode bytes = some store) : store.encode = bytes ∧ store.Encodable := by
  obtain ⟨e, f⟩ := kairos_store_spec (whole_spec decoded)
  exact ⟨by simpa using e, f⟩

theorem chronos_store_encode_decode {bytes : Mtc.Bytes} {store : Chronos.TrustStore}
    (decoded : Chronos.TrustStore.decode bytes = some store) :
    store.encode = bytes ∧ store.Encodable := by
  obtain ⟨e, f⟩ := chronos_store_spec (whole_spec decoded)
  exact ⟨by simpa using e, f⟩

theorem kairos_witness_encode_decode {bytes : Mtc.Bytes} {w : Kairos.Witness}
    (decoded : Kairos.Witness.decode bytes = some w) : w.encode = bytes ∧ w.Encodable := by
  obtain ⟨e, f⟩ := kairos_witness_spec (whole_spec decoded)
  exact ⟨by simpa using e, f⟩

theorem chronos_witness_encode_decode {bytes : Mtc.Bytes} {w : Chronos.Witness}
    (decoded : Chronos.Witness.decode bytes = some w) : w.encode = bytes ∧ w.Encodable := by
  obtain ⟨e, f⟩ := chronos_witness_spec (whole_spec decoded)
  exact ⟨by simpa using e, f⟩

/-! ## Kinds of file -/

theorem magics :
    (∀ s : Kairos.TrustStore, s.encode.take 8 = kairosStoreMagic) ∧
    (∀ w : Kairos.Witness, w.encode.take 8 = Wire.kairosTag) ∧
    (∀ s : Chronos.TrustStore, s.encode.take 8 = chronosStoreMagic) ∧
    (∀ w : Chronos.Witness, w.encode.take 8 = Wire.chronosTag) := by
  refine ⟨fun s => ?_, fun w => ?_, fun s => ?_, fun w => ?_⟩
  · simp only [Kairos.TrustStore.encode, List.append_assoc]
    exact List.take_left' rfl
  · simp only [Kairos.Witness.encode, Kairos.Entry.encode, List.append_assoc]
    exact List.take_left' rfl
  · simp only [Chronos.TrustStore.encode, List.append_assoc]
    exact List.take_left' rfl
  · simp only [Chronos.Witness.encode, Chronos.Entry.encode, List.append_assoc]
    exact List.take_left' rfl

/-- A decoded file begins with the magic of its kind. -/
theorem decoded_magic {bytes encoded magic : Mtc.Bytes} (same : encoded = bytes)
    (head : encoded.take 8 = magic) : bytes.take 8 = magic := same ▸ head

theorem kairos_cert_not_chronos_cert (w : Kairos.Witness) : Chronos.Witness.decode w.encode = none := by
  cases h : Chronos.Witness.decode w.encode with
  | none => rfl
  | some w' =>
    have := decoded_magic (chronos_witness_encode_decode h).1 (magics.2.2.2 w')
    rw [magics.2.1 w] at this
    exact absurd this (by decide)

theorem chronos_cert_not_kairos_cert (w : Chronos.Witness) : Kairos.Witness.decode w.encode = none := by
  cases h : Kairos.Witness.decode w.encode with
  | none => rfl
  | some w' =>
    have := decoded_magic (kairos_witness_encode_decode h).1 (magics.2.1 w')
    rw [magics.2.2.2 w] at this
    exact absurd this (by decide)

theorem kairos_store_not_chronos_store (s : Kairos.TrustStore) :
    Chronos.TrustStore.decode s.encode = none := by
  cases h : Chronos.TrustStore.decode s.encode with
  | none => rfl
  | some s' =>
    have := decoded_magic (chronos_store_encode_decode h).1 (magics.2.2.1 s')
    rw [magics.1 s] at this
    exact absurd this (by decide)

theorem chronos_store_not_kairos_store (s : Chronos.TrustStore) :
    Kairos.TrustStore.decode s.encode = none := by
  cases h : Kairos.TrustStore.decode s.encode with
  | none => rfl
  | some s' =>
    have := decoded_magic (kairos_store_encode_decode h).1 (magics.1 s')
    rw [magics.2.2.1 s] at this
    exact absurd this (by decide)

theorem kairos_cert_not_store (w : Kairos.Witness) : Kairos.TrustStore.decode w.encode = none := by
  cases h : Kairos.TrustStore.decode w.encode with
  | none => rfl
  | some s' =>
    have := decoded_magic (kairos_store_encode_decode h).1 (magics.1 s')
    rw [magics.2.1 w] at this
    exact absurd this (by decide)

theorem chronos_cert_not_store (w : Chronos.Witness) : Chronos.TrustStore.decode w.encode = none := by
  cases h : Chronos.TrustStore.decode w.encode with
  | none => rfl
  | some s' =>
    have := decoded_magic (chronos_store_encode_decode h).1 (magics.2.2.1 s')
    rw [magics.2.2.2 w] at this
    exact absurd this (by decide)

end Silmaril.Proofs.Elf.Link.Storeld.Admission.Codec
