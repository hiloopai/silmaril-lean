module

import Silmaril.Formats.Xml.Codec.Carrier.Thms

/-! # Kernel-checked examples of Document-carrier formats

* Identity and normalization: a pair of byte documents differing in prefix and
  attribute order is related by the PER of `toBytes.obj normalizedFormat` and
  not by that of `toBytes.obj identityFormat`.
* XHTML: `<html/>` in no namespace is read by the identity format and not by
  the XHTML format; in the XHTML namespace it is read by both.
-/

namespace Silmaril.Formats.Xml.Codec.Carrier.Examples

open Silmaril.Formats.Xml
open Silmaril.Formats.Xml.Codec
open Silmaril.Formats.Xml.Adapter (plainOf)

abbrev u (s : String) : Xml.Bytes := Silmaril.Unicode.utf8 s

def nsA : Xml.Bytes := u "<p:a xmlns:p='urn:x' x='1' y='2'/>"
def nsB : Xml.Bytes := u "<a xmlns='urn:x' y='2' x='1'/>"

theorem normalized_relates : (PER.ofRelation (toBytes.obj normalizedFormat).rel).rel nsA nsB := by
  rw [ofRelation_toBytes_normalized]
  have h : (parse? nsA).map normalize = (parse? nsB).map normalize ∧ (parse? nsA).isSome := by
    decide +kernel
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp h.2
  rw [hd] at h
  obtain ⟨d', hd', he⟩ := Option.map_eq_some_iff.mp h.1.symm
  exact ⟨d, d', hd, hd', he.symm⟩

theorem identity_separates : ¬ (PER.ofRelation (toBytes.obj identityFormat).rel).rel nsA nsB := by
  rw [ofRelation_toBytes_identity]
  rintro ⟨d, hd, hd'⟩
  have h : (parse? nsA).map (fun d => plainOf d.root) ≠ (parse? nsB).map (fun d => plainOf d.root) := by
    decide +kernel
  simp [hd, hd'] at h

def bare : Xml.Bytes := u "<html/>"
def xhtml : Xml.Bytes := u "<html xmlns='http://www.w3.org/1999/xhtml'><body/></html>"

theorem bare_identity_not_xhtml :
    (toBytes.obj identityFormat).rel.Encodable bare ∧ ¬ (toBytes.obj xhtmlFormat).rel.Encodable bare := by
  rw [toBytes_obj_rel, toBytes_xhtml]
  have hs : (parse? bare).isSome := by decide +kernel
  have hv : (parse? bare).map Xhtml.documentValid = some false := by decide +kernel
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hs
  refine ⟨⟨d, d, hd, rfl⟩, ?_⟩
  rintro ⟨x, hx⟩
  obtain ⟨hp, hx⟩ := (Xhtml.bytesRelation_iff bare (x : Xml.Document)).mp hx
  rw [hp] at hv
  have : Xhtml.documentValid x = false := Option.some.inj hv
  rw [hx] at this; cases this

theorem xhtml_read : (toBytes.obj xhtmlFormat).rel.Encodable xhtml := by
  rw [toBytes_xhtml]
  have hv : (parse? xhtml).map Xhtml.documentValid = some true := by decide +kernel
  obtain ⟨d, hd, hv⟩ := Option.map_eq_some_iff.mp hv
  exact ⟨d, (Xhtml.bytesRelation_iff _ _).mpr ⟨hd, hv⟩⟩

end Silmaril.Formats.Xml.Codec.Carrier.Examples
