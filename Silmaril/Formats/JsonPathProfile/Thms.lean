module

public import Silmaril.Formats.JsonPathProfile.Defs

import Silmaril.Proofs.Formats.JsonPathProfile.Agreement

public section

namespace Silmaril.Formats.JsonPathProfile

/-- Without end-relative steps, resolution agrees with the checked wire path
on selected values, absence and lookup errors. -/
theorem resolve_ofAbsolute {N : Type} (root : JsonWire.Ast N) (path : JsonPath) :
    resolve root (ReadPath.ofAbsolute path) = JsonWire.Path.resolve root path :=
  Proofs.Formats.JsonPathProfile.resolve_ofAbsolute root path

/-- An end-relative read selects exactly the element whose index plus the
positive distance equals the array length. -/
theorem fromEnd_eq_ok_some_iff {N : Type} (items : JsonWire.Syn N .arr)
    (distance : EndDistance) (target : JsonWire.Ast N) :
    resolveStep (.list items) (.fromEnd distance) = .ok (some target) ↔
      ∃ i : Nat, i + distance.val = items.toList.length ∧ items.toList[i]? = some target :=
  Proofs.Formats.JsonPathProfile.fromEnd_eq_ok_some_iff items distance target

theorem Rfc9535.lower_ofReadPath {path : ReadPath} (h : path.IsShared) :
    lower (ofReadPath path) = .ok path :=
  Proofs.Formats.JsonPathProfile.rfc_lower_ofReadPath h

theorem SQLite.lower_ofReadPath {path : ReadPath} (h : path.IsShared) :
    lowerRead (ofReadPath path) = .ok path :=
  Proofs.Formats.JsonPathProfile.sqlite_lower_ofReadPath h

/-- Both dialect encodings of a shared path admit the same JSON lookup on
every root, before either a singular fallback or SQL projection. -/
theorem shared_resolve {N : Type} (root : JsonWire.Ast N) {path : ReadPath}
    (h : path.IsShared) :
    (Rfc9535.lower (Rfc9535.ofReadPath path)).map (resolve root) = .ok (resolve root path) ∧
    (SQLite.lowerRead (SQLite.ofReadPath path)).map (resolve root) = .ok (resolve root path) := by
  rw [Rfc9535.lower_ofReadPath h, SQLite.lower_ofReadPath h]
  exact ⟨rfl, rfl⟩

theorem resolveD_eq_ok_of_present {N : Type} {root target : JsonWire.Ast N} {path : ReadPath}
    (h : resolve root path = .ok (some target)) (fallback : JsonWire.Ast N) :
    resolveD root path fallback = .ok target := by
  simp [resolveD, h, Except.map]

end Silmaril.Formats.JsonPathProfile
