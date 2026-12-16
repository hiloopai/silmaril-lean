module

public import Silmaril.Dwarf.Location.Decode.Defs

/-! # Eager generic-stack evaluation for DWARF call-frame expressions -/

@[expose] public section

namespace Silmaril.Dwarf.Location

inductive ScalarError where
  | decode (e : DecodeError)
  | fault (e : Fault)
  | unsupported
  | missingWord (address : Nat)
  deriving DecidableEq, Repr

def scalarWord (s : Size) (x : Nat) : Except ScalarError Nat :=
  if x < s.modulus then .ok x else .error (.fault .invalidWidth)

/-- Every register and load supplies an unsigned address-sized word. Reads
are eager, even if the result is subsequently dropped. -/
def scalarStep (size : Size) (reg load : Nat → Option Nat) (stack : List Nat) (op : Op) :
    Except ScalarError (List Nat) := do
  match op, stack with
  | .push (.address a), s => return (← scalarWord size a) :: s
  | .push (.literal n), s => return size.wrap n :: s
  | .push (.based r d), s =>
    let some v := reg r | throw (.fault (.missingRegister r))
    return size.wrap (Int.ofNat (← scalarWord size v) + d) :: s
  | .binary b, y :: x :: s => return (← (b.apply size x y).mapError .fault) :: s
  | .add n, x :: s => return (x + n) % size.modulus :: s
  | .deref n, a :: s =>
    if n != size.bytes then throw .unsupported
    if a + n > size.modulus then throw (.fault .addressOverflow)
    let some x := load a | throw (.missingWord a)
    return (← scalarWord size x) :: s
  | .swap, x :: y :: s => return y :: x :: s
  | .rot, x :: y :: z :: s => return y :: z :: x :: s
  | .drop, _ :: s => return s
  | .pick i, s =>
    let some x := s[i]? | throw (.decode .badStack)
    return x :: s
  | .nop, s => return s
  | .push _, _ | .terminal _, _ | .stackValue, _ | .piece .., _
  | .castTo .., _ | .typedDeref _, _ => throw .unsupported
  | _, _ => throw (.decode .badStack)

def scalarSize : Nat → Except ScalarError Size
  | 4 => .ok .word
  | 8 => .ok .double
  | _ => .error (.fault .invalidWidth)

/-- Full-word, little-endian 32/64-bit call-frame profile. Seed with the CFA
for register rules, or use an empty stack for a CFA rule. Return the top. -/
def evalScalar (width : Nat) (reg load : Nat → Option Nat) (initial : Option Nat)
    (bytes : List UInt8) : Except ScalarError Nat := do
  let size ← scalarSize width
  let ctx : Context := { version := .v4, size }
  let ops ← (readOps ctx (Wire.Cursor.ofBytes ⟨bytes.toArray⟩)).mapError .decode
  if ops.isEmpty then throw (.decode .badDescription)
  let seed ← initial.toList.mapM (scalarWord size)
  let x :: _ ← ops.foldlM (scalarStep size reg load) seed | throw (.decode .badStack)
  scalarWord size x

end Silmaril.Dwarf.Location
