module

public import Silmaril.Dwarf.Wire.Defs

/-! # DWARF preprocessing information (§6.3) -/

@[expose] public section
namespace Silmaril.Dwarf.Macros
open Wire

/-- A file index is relative to a particular line table. -/
structure File where
  table : Nat
  index : Nat
  deriving DecidableEq, Repr

/-- Preprocessor events in encounter order. Preserve the raw directive operand. -/
inductive Event where
  | define (line : Nat) (operand : List UInt8)
  | undefine (line : Nat) (operand : List UInt8)
  | enter (line : Nat) (file : File)
  | leave
  deriving DecidableEq, Repr

/-- Well-nested file stack. Definitions before entering the main file are allowed. -/
inductive Nested : Nat → List Event → Prop where
  | done : Nested 0 []
  | define {depth line text rest} : Nested depth rest → Nested depth (.define line text :: rest)
  | undefine {depth line text rest} : Nested depth rest → Nested depth (.undefine line text :: rest)
  | enter {depth line file rest} : Nested (depth + 1) rest → Nested depth (.enter line file :: rest)
  | leave {depth rest} : Nested depth rest → Nested (depth + 1) (.leave :: rest)

def balanced : Nat → List Event → Bool
  | depth, [] => depth == 0
  | depth, .enter .. :: rest => balanced (depth + 1) rest
  | 0, .leave :: _ => false
  | depth + 1, .leave :: rest => balanced depth rest
  | depth, _ :: rest => balanced depth rest

/-- Compare with an independently supplied preprocessing log, preserving order. -/
def validate (actual expected : List Event) : Bool :=
  balanced 0 actual && decide (actual = expected)

end Silmaril.Dwarf.Macros
end
