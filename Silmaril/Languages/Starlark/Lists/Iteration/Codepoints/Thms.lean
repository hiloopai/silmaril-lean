module

public import Silmaril.Languages.Starlark.Lists.Iteration.Codepoints.Defs
import Silmaril.Proofs.Languages.Starlark.Lists.Iteration.Codepoints

public section

namespace Silmaril.Languages.Starlark.Lists.Iteration

/-- Canonical prefix recognition works at any offset, even in malformed input. -/
theorem runePrefix_iff (cursor : RuneCursor) (c : Char) :
    RunePrefix cursor c ↔ cursor.source.utf8DecodeChar? cursor.offset = some c :=
  Proofs.Languages.Starlark.Lists.Iteration.prefix_iff cursor c

/-- Exhaustion, valid scalar and one-byte recovery are exact and exclusive. -/
theorem runeSteps_iff (cursor : RuneCursor) (out : Option (Char × RuneCursor)) :
    RuneSteps cursor out ↔ cursor.advance = out :=
  Proofs.Languages.Starlark.Lists.Iteration.runeSteps_iff cursor out

theorem runeCollects_iff (ordinal : Bool) (cursor : RuneCursor) (out : List Value) :
    RuneCollects ordinal cursor out ↔ cursor.collect ordinal = out :=
  Proofs.Languages.Starlark.Lists.Iteration.runeCollects_iff ordinal cursor out

/-- A decisive visit has no premise about any following byte. -/
theorem runeTests_iff (ordinal stop : Bool) (cursor : RuneCursor) (out : Bool) :
    RuneTests ordinal stop cursor out ↔ cursor.test ordinal stop = out :=
  Proofs.Languages.Starlark.Lists.Iteration.runeTests_iff ordinal stop cursor out

end Silmaril.Languages.Starlark.Lists.Iteration
