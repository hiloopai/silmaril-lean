module

public import Silmaril.X86.Assembly.Body.Defs
public meta import Silmaril.X86.Assembly.Body.Defs
public import Silmaril.X86.Assembly.Notation.Defs

/-! Checked string literals for the straight-line x86-64 register profile. -/

public meta section

namespace Silmaril.X86.Assembly.Body

open Lean

/-- Assemble Intel-style text with the canonical encoder and check the whole-body round trip. -/
macro "x86body% " source:str : term => do
  match validate source.getString with
  | .error message => Macro.throwErrorAt source s!"x86 body: {message}"
  | .ok () =>
    `(term| ({
      instructions := x86% $source
      parses := by rfl
      profile := by rfl
      roundTrip := by decide +kernel
    } : Literal $source))

end Silmaril.X86.Assembly.Body
