module

public import Silmaril.X86.Basic

/-! Word-sized arguments for the SysV INTEGER-register execution profile. -/
@[expose] public section
namespace Silmaril.Machine.Lemon.Native

open Silmaril.X86 (Word)

/-- Low canonical Linux user addresses. Null is reserved for C failure results. -/
def userLimit : Nat := 2 ^ 47

/-- All arguments here are INTEGER-class register chunks. A chunk of an aggregate
can omit padding, as for the second eightbyte of SQLite's by-value Token. -/
inductive Arg where
  | word (value : Word)
  | int (value : BitVec 32)

/-- The abstract word agrees with the register chunk, ignoring unused high bits. -/
def Arg.matchesWord : Arg → Word → Prop
  | .word w, value => value = w
  | .int i, value => value.setWidth 32 = i

end Silmaril.Machine.Lemon.Native
