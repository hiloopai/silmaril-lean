module

public import Silmaril.Languages.Starlark.Functions.Builtins.StringCharacter.Scan.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

/-- Unicode White_Space as used by Go 1.25.14's unicode.IsSpace. -/
def IsSplitSpace (c : Char) : Prop :=
  let n := c.toNat
  (9 ≤ n ∧ n ≤ 13) ∨ n = 32 ∨ n = 133 ∨ n = 160 ∨ n = 5760 ∨
    (8192 ≤ n ∧ n ≤ 8202) ∨ n = 8232 ∨ n = 8233 ∨ n = 8239 ∨ n = 8287 ∨ n = 12288

instance (c : Char) : Decidable (IsSplitSpace c) := by
  unfold IsSplitSpace
  infer_instance

/-- Classify the UTF-8 scalars in order, stopping at the first nonspace.
An empty string has no whitespace to report. -/
def stringIsSpace (text : String) : Bool :=
  scanStringScalars (fun c => decide (IsSplitSpace c)) text

end Silmaril.Languages.Starlark.Functions.Builtins
