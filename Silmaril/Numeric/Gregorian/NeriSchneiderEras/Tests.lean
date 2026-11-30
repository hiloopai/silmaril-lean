module

import Silmaril.Numeric.Gregorian.NeriSchneiderEras.Thms
meta import Silmaril.Numeric.Gregorian.NeriSchneiderEras.Defs
meta import Silmaril.Numeric.Gregorian.Joffe.Defs

/-! C++20 replay fixtures from the pinned converter, with the civil/day
observations and inverse on either side of the signed exactness interval. -/

open Silmaril.Numeric.Gregorian
open Silmaril.Numeric.Gregorian.NeriSchneiderEras
open Silmaril.Numeric.Gregorian.DateConversionReferences

#guard dayBias == 2147468786 && yearBias == 5877600

#guard ([
    (-2147483648, ⟨5881580, 7, 12⟩), (-2147468787, ⟨5881621, 3, 20⟩),
    (-2147468786, ⟨-5877600, 3, 1⟩), (-2147468785, ⟨-5877600, 3, 2⟩),
    (-12699422, ⟨-32800, 3, 1⟩), (-208188, ⟨1400, 1, 1⟩),
    (-25509, ⟨1900, 2, 28⟩), (-25508, ⟨1900, 3, 1⟩), (0, ⟨1970, 1, 1⟩),
    (11016, ⟨2000, 2, 29⟩), (2932896, ⟨9999, 12, 31⟩),
    (1061042401, ⟨2907005, 6, 5⟩), (1061042402, ⟨2907005, 6, 6⟩),
    (2147483647, ⟨5881580, 7, 11⟩)] : List (Int32 × CivilDate)).all
  (fun (d, date) => decodeWord d == date &&
    encodeWord (Int32.ofInt date.year) (UInt32.ofNat date.month) (UInt32.ofNat date.day) == d)

#guard (decodeWord (-2147483648)).toEpochDay? == some 2147483648
#guard (decodeWord (-2147468787)).toEpochDay? == some 2147498509
#guard decodedEpochDayError (some (decodeWord (-2147468787)))
  (some (Joffe.article2Word (-2147468787))) == some 4294967296
#guard decodedEpochDayError (some (decodeWord (-2147468786)))
  (some (Joffe.article2Word (-2147468786))) == some 0

#guard (⟨-5877600, 2, 29⟩ : CivilDate).toEpochDay? == some (-2147468787)
#guard encodeWord (-5877600) 2 29 == -1105939217
#guard (⟨5881580, 7, 12⟩ : CivilDate).toEpochDay? == some 2147483648
#guard encodeWord 5881580 7 12 == -2147483648

-- Pin the transitive axiom set of every exported theorem.

/-- info: 'Silmaril.Numeric.Gregorian.NeriSchneiderEras.decode_exact' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms decode_exact

/-- info: 'Silmaril.Numeric.Gregorian.NeriSchneiderEras.decodeWord_eq' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms decodeWord_eq

/-- info: 'Silmaril.Numeric.Gregorian.NeriSchneiderEras.decodeWord_toEpochDay' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms decodeWord_toEpochDay

/-- info: 'Silmaril.Numeric.Gregorian.NeriSchneiderEras.decodeWord_exact_iff' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms decodeWord_exact_iff

/-- info: 'Silmaril.Numeric.Gregorian.NeriSchneiderEras.encode_exact' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms encode_exact

/-- info: 'Silmaril.Numeric.Gregorian.NeriSchneiderEras.encodeRange_iff' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms encodeRange_iff

/-- info: 'Silmaril.Numeric.Gregorian.NeriSchneiderEras.encodeWord_eq' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms encodeWord_eq

/-- info: 'Silmaril.Numeric.Gregorian.NeriSchneiderEras.encodeWord_toInt' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms encodeWord_toInt

/-- info: 'Silmaril.Numeric.Gregorian.NeriSchneiderEras.encodeWord_exact_iff' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms encodeWord_exact_iff

/-- info: 'Silmaril.Numeric.Gregorian.NeriSchneiderEras.decodeWord_encodeWord' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms decodeWord_encodeWord

/-- info: 'Silmaril.Numeric.Gregorian.NeriSchneiderEras.encodeWord_decodeWord' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms encodeWord_decodeWord

/-- info: 'Silmaril.Numeric.Gregorian.NeriSchneiderEras.boost_agree' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms boost_agree

/-- info: 'Silmaril.Numeric.Gregorian.NeriSchneiderEras.neri_agree' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms neri_agree

/-- info: 'Silmaril.Numeric.Gregorian.NeriSchneiderEras.article2_agree' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms article2_agree

/-- info: 'Silmaril.Numeric.Gregorian.NeriSchneiderEras.article2_error' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms article2_error
