module

import Silmaril.Numeric.BenJoffeFast64Int32.Thms
meta import Silmaril.Numeric.Gregorian.Defs

namespace Silmaril.Numeric.BenJoffeFast64Int32

open Gregorian (CivilDate)
open BenJoffeFastDate64 (Profile)

private structure Fixture where
  input : Int
  reverse : Nat
  source : CivilDate
  gregorian : CivilDate
  error : Int

private def fixtures : List Fixture :=
  [⟨-2147483648, 7171, ⟨5881580, 7, 12⟩, ⟨-5877641, 6, 23⟩, 4294967296⟩,
   ⟨-2147483647, 7170, ⟨5881580, 7, 13⟩, ⟨-5877641, 6, 24⟩, 4294967296⟩,
   ⟨-2147476478, 1, ⟨5881600, 2, 28⟩, ⟨-5877621, 2, 8⟩, 4294967296⟩,
   ⟨-2147476477, 0, ⟨5881600, 2, 29⟩, ⟨-5877621, 2, 9⟩, 4294967296⟩,
   ⟨-2147476476, 4294967295, ⟨-5877621, 2, 10⟩, ⟨-5877621, 2, 10⟩, 0⟩,
   ⟨-2147476475, 4294967294, ⟨-5877621, 2, 11⟩, ⟨-5877621, 2, 11⟩, 0⟩,
   ⟨-719528, 2148210347, ⟨0, 1, 1⟩, ⟨0, 1, 1⟩, 0⟩,
   ⟨-1, 2147490820, ⟨1969, 12, 31⟩, ⟨1969, 12, 31⟩, 0⟩,
   ⟨0, 2147490819, ⟨1970, 1, 1⟩, ⟨1970, 1, 1⟩, 0⟩,
   ⟨11016, 2147479803, ⟨2000, 2, 29⟩, ⟨2000, 2, 29⟩, 0⟩,
   ⟨2147483646, 7173, ⟨5881580, 7, 10⟩, ⟨5881580, 7, 10⟩, 0⟩,
   ⟨2147483647, 7172, ⟨5881580, 7, 11⟩, ⟨5881580, 7, 11⟩, 0⟩]

private def Fixture.checkWords (profile : Profile) (f : Fixture) : Bool :=
  let input := BitVec.ofInt 32 f.input
  decide (input.toInt = f.input) &&
  decide ((reverseWord input).toNat = f.reverse) &&
  decide (decodeWord profile input = f.source) &&
  decide (encodeWord f.source = input) &&
  decide ((encodeWord f.gregorian).toInt = f.input)

example : fixtures.all (Fixture.checkWords .arm) = true := by decide +kernel
example : fixtures.all (Fixture.checkWords .other) = true := by decide +kernel

private def Fixture.checkCalendar (f : Fixture) : Bool :=
  decide (f.gregorian.toEpochDay? = some f.input) &&
  decide (f.source.toEpochDay? = some (f.input + f.error))

#guard fixtures.all Fixture.checkCalendar

end Silmaril.Numeric.BenJoffeFast64Int32
