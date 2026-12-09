module

public import Silmaril.Formats.Dasl.Fisl.Defs

@[expose] public section

namespace Silmaril.Formats.Dasl.Fisl

theorem validLocation_has_address {profile : Profile} {location : Location}
    (h : validLocation profile location) : location.addrs ≠ [] := by
  simp only [validLocation, Bool.and_eq_true] at h
  intro hempty
  rw [hempty] at h
  simp at h

theorem validLocation_addr_valid {profile : Profile} {location : Location}
    (h : validLocation profile location) {addr : Addr} (ha : addr ∈ location.addrs) :
    validAddr profile addr := by
  simp only [validLocation, Bool.and_eq_true] at h
  have hall := h.1.2
  exact List.all_eq_true.mp hall addr ha

theorem effectiveExpiry_record_only (profile : Profile) (record : String) (addr : Addr)
    (h : addr.expires = none) :
    effectiveExpiry profile (some record) addr = some record := by
  simp [effectiveExpiry, h]

theorem effectiveExpiry_addr_only (profile : Profile) (addr : Addr) (expiry : String)
    (h : addr.expires = some expiry) :
    effectiveExpiry profile none addr = some expiry := by
  simp [effectiveExpiry, h]

theorem effectiveExpiry_is_one_of_two (profile : Profile) (record expiry : String)
    (addr : Addr) (h : addr.expires = some expiry) :
    effectiveExpiry profile (some record) addr =
      if profile.datetimeLE record expiry then some record else some expiry := by
  simp [effectiveExpiry, h]

theorem parseJson_rejects_non_object : parseJson? "null" = none := by
  decide +kernel

theorem parseJsonl_empty : parseJsonl? "" = some [] := by
  rfl

end Silmaril.Formats.Dasl.Fisl
