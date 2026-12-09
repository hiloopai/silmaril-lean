module

public import Silmaril.Formats.Multibase.Defs
import Silmaril.Formats.Base32.Thms
import Silmaril.Formats.Base58.Thms
import Silmaril.Formats.Base64.Thms

public section

namespace Silmaril.Proofs.Formats.Multibase

open Silmaril.Multibase

theorem decodePayload?_eq_some_iff (profile : Profile) {text : String} {bytes : List UInt8} :
    profile.decodePayload? text = some bytes ↔ profile.encodePayload bytes = text := by
  cases profile <;>
    first
    | exact Base16.decode?_eq_some_iff _
    | exact Base32.Profile.decode?_eq_some_iff _
    | exact Base32.decode?_eq_some_iff _
    | exact Base58.decode?_eq_some_iff
    | exact Base64.Profile.decode?_eq_some_iff _

theorem lookup_supported_iff {code : Char} {profile : Profile} :
    (∃ name status, lookup code = some (.supported profile name status)) ↔
      code = profile.code := by
  constructor
  · rintro ⟨name, status, h⟩
    have hcode := List.find?_some h
    exact (beq_iff_eq.mp hcode).symm
  · rintro rfl
    cases profile <;> exact ⟨_, _, rfl⟩

theorem decode_encode (profile : Profile) (bytes : List UInt8) :
    decode (encode profile bytes) = .ok (profile, bytes) := by
  obtain ⟨_, _, hlookup⟩ := (lookup_supported_iff (profile := profile)).mpr rfl
  have hpayload := (decodePayload?_eq_some_iff profile).mpr (rfl :
    profile.encodePayload bytes = profile.encodePayload bytes)
  simp [decode, encode, String.toList_append, hlookup, hpayload]

theorem decode_eq_ok_iff {text : String} {profile : Profile} {bytes : List UInt8} :
    decode text = .ok (profile, bytes) ↔ encode profile bytes = text := by
  constructor
  · intro h
    cases htext : text.toList with
    | nil => simp [decode, htext] at h
    | cons code payload =>
      cases hlookup : lookup code with
      | none => simp [decode, htext, hlookup] at h
      | some entry =>
        cases entry with
        | unsupported => simp [decode, htext, hlookup] at h
        | supported found name status =>
          cases hpayload : found.decodePayload? (String.ofList payload) with
          | none => simp [decode, htext, hlookup, hpayload] at h
          | some result =>
            simp only [decode, htext, hlookup, hpayload, Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have hcode := lookup_supported_iff.mp ⟨name, status, hlookup⟩
            rw [encode, (decodePayload?_eq_some_iff _).mp hpayload, ← hcode]
            apply String.toList_injective
            simp [String.toList_append, htext]
  · rintro rfl
    exact decode_encode profile bytes

end Silmaril.Proofs.Formats.Multibase
