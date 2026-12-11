module

public import Silmaril.X86.Features.Ext.X87.Arith
import Silmaril.X86.Features.Ext.X87.Extended80.Examples

open Silmaril.Numeric.Ieee754 (X87Extended80)
open Silmaril.X86.Features

namespace Bench

@[expose] public def digest (s : Bool) (e : Nat) (j : Bool) : Nat :=
  (if s then 65536 else 0) + 2 * e + (if j then 1 else 0)

@[expose] public def words (x : X87Extended80) : Nat :=
  digest x.sign x.exponent x.integerBit

@[expose] public def packed (b : BitVec 80) : Nat :=
  digest (Fpu.sign80 b) (Fpu.exp80 b) (b.getLsbD 63)

@[expose] public def split (b : BitVec 80) : Nat :=
  words (.ofBits b)

@[expose] public def roundedWords (i : Nat) : Nat :=
  let r := Fpu.Extended80.roundExt 53 .nearest (i % 2 == 1) (2^63 + 17*i) (-63) false {}
  words r.value + (if r.c1 then 1 else 0)

@[expose] public def roundedPacked (i : Nat) : Nat :=
  let r := Fpu.roundExt 53 .nearest (i % 2 == 1) (2^63 + 17*i) (-63) false {}
  packed r.value + (if r.c1 then 1 else 0)

-- A whole number of passes over the inputs. The clock-dependent starting
-- index prevents the compiler from lifting a pure scan out of the timed call.
@[noinline] def scan (f : Nat → Nat) (n start : Nat) : Nat := Id.run do
  let mut sum := 0
  for i in [:n] do
    sum := sum + f ((start + i) % 1024)
  return sum

def sample (i : Nat) : X87Extended80 :=
  ⟨UInt16.ofNat (i * 40503), UInt64.ofNat (i * 11400714819323198485)⟩

def run : IO Unit := do
  unless Fpu.Extended80.roundingChecks do throw <| IO.userError "rounding regression"
  let xs := ((List.range 1024).map sample).toArray
  let bs := xs.map X87Extended80.toBits
  for x in xs do
    let b := x.toBits
    unless X87Extended80.ofBits b == x && packed b == words x do
      throw <| IO.userError "word/register mismatch"
  let tasks : List (String × Nat × (Nat → Nat)) :=
    [("words", 256, fun i => words (xs.getD i (.zero false))),
     ("packed", 256, fun i => packed (bs.getD i 0)),
     ("split", 256, fun i => split (bs.getD i 0)),
     ("roundedWords", 16, roundedWords), ("roundedPacked", 16, roundedPacked)]
  IO.println "trial,operation,count,nanoseconds,checksum"
  for trial in [:6] do
    for (name, passes, f) in (if trial % 2 == 0 then tasks else tasks.reverse) do
      let n := 1024 * passes
      let start ← IO.monoNanosNow
      let sum := scan f n (start % 1024)
      let elapsed := (← IO.monoNanosNow) - start
      if trial > 0 then IO.println s!"{trial},{name},{n},{elapsed},{sum}"

end Bench

public def main : IO Unit := Bench.run
