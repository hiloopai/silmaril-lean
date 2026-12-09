module

public import Silmaril.Formats.JsonWire.Path.Defs

import Silmaril.Proofs.Formats.JsonWire.Path

public section

namespace Silmaril.Formats.JsonWire.Path

variable {N : Type} {root target : Ast N} {steps : Steps}

theorem resolve_eq_ok_some_iff :
    resolve root steps = .ok (some target) ↔ Reaches root steps target :=
  Proofs.Formats.JsonWire.Path.resolve_eq_ok_some_iff

theorem get?_eq_some_iff : get? root steps = some target ↔ Reaches root steps target :=
  Proofs.Formats.JsonWire.Path.get?_eq_some_iff

/-- A single key step agrees with the wire AST's unique-member lookup. -/
theorem get?_singleton_key (root : Ast N) (name : String) :
    get? root [.key name] = getMember? root name :=
  Proofs.Formats.JsonWire.Path.get?_singleton_key root name

theorem Reaches.functional {other : Ast N} (h : Reaches root steps target)
    (h' : Reaches root steps other) : target = other :=
  Option.some.inj (Except.ok.inj ((resolve_eq_ok_some_iff.mpr h).symm.trans
    (resolve_eq_ok_some_iff.mpr h')))

/-- A successful prefix continues at its selected node. Absence and errors
stop lookup before the suffix is evaluated. -/
theorem resolve_append (root : Ast N) (initial remaining : Steps) :
    resolve root (initial ++ remaining) =
      match resolve root initial with
      | .ok (some child) => resolve child remaining
      | .ok none => .ok none
      | .error e => .error e :=
  Proofs.Formats.JsonWire.Path.resolve_append root initial remaining

theorem reaches_append_iff {initial remaining : Steps} :
    Reaches root (initial ++ remaining) target ↔
      ∃ child, Reaches root initial child ∧ Reaches child remaining target :=
  Proofs.Formats.JsonWire.Path.reaches_append_iff

/-- Every caller fallback yields the same result on a successful path. -/
theorem getD_eq_ok_of_reaches (h : Reaches root steps target) (fallback : Ast N) :
    getD root steps fallback = .ok target := by
  simp [getD, resolve_eq_ok_some_iff.mpr h, Except.map]

theorem getD_eq_ok_of_missing (h : resolve root steps = .ok none) (fallback : Ast N) :
    getD root steps fallback = .ok fallback := by
  simp [getD, h, Except.map]

theorem getD_eq_error_of_resolve {e : LookupError} (h : resolve root steps = .error e)
    (fallback : Ast N) : getD root steps fallback = .error e := by
  simp [getD, h, Except.map]

end Silmaril.Formats.JsonWire.Path
