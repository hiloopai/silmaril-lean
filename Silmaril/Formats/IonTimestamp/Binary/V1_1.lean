module

public import Silmaril.Formats.IonTimestamp.Defs
public import Silmaril.Formats.IonTimestamp.Binary.Primitives

/-! # Ion 1.1 draft timestamp bodies

The opcode table and bit diagrams are pinned in `docs/projects/numerics/ion-timestamp.md`.
Calendar and clock fields are local (UTC for unknown offset).
-/

@[expose] public section

namespace Silmaril.Formats.IonTimestamp.Binary.V1_1

open Silmaril.Formats.IonTimestamp.Binary.Internal

inductive ShortForm where
  | year | month | day | minute | second | milli | micro | nano
  | minuteOffset | secondOffset | milliOffset | microOffset | nanoOffset
  deriving DecidableEq, Repr

def ShortForm.ofOpcode? : UInt8 → Option ShortForm
  | 0x80 => some .year
  | 0x81 => some .month
  | 0x82 => some .day
  | 0x83 => some .minute
  | 0x84 => some .second
  | 0x85 => some .milli
  | 0x86 => some .micro
  | 0x87 => some .nano
  | 0x88 => some .minuteOffset
  | 0x89 => some .secondOffset
  | 0x8A => some .milliOffset
  | 0x8B => some .microOffset
  | 0x8C => some .nanoOffset
  | _ => none

def ShortForm.size : ShortForm → Nat
  | .year => 1
  | .month | .day => 2
  | .minute => 4
  | .second | .minuteOffset | .secondOffset => 5
  | .milli => 6
  | .micro | .milliOffset => 7
  | .nano | .microOffset => 8
  | .nanoOffset => 9

/-- Extract a little-endian bit field at a zero-based offset. -/
def bits (word start width : Nat) : Nat :=
  (word >>> start) % (2 ^ width)

def ShortForm.quarterHourOffset : ShortForm → Bool
  | .minuteOffset | .secondOffset | .milliOffset | .microOffset | .nanoOffset => true
  | _ => false

def ShortForm.fractionLayout : ShortForm → Option (Nat × Nat)
  | .milli | .milliOffset => some (3, 10)
  | .micro | .microOffset => some (6, 20)
  | .nano | .nanoOffset => some (9, 30)
  | _ => none

def ShortForm.offset? (form : ShortForm) (word : Nat) : Option Offset :=
  if !form.quarterHourOffset then
    some (if bits word 27 1 == 0 then .unknown else .known 0)
  else
    let code := bits word 27 7
    if code == 127 then some .unknown
    else if code ≤ 112 then some (.known ((code : Int) * 15 - 840))
    else none

def ShortForm.clock? (form : ShortForm) (word : Nat) (date : Day) : Option Detail := do
  let offset ← form.offset? word
  let time : Minute := ⟨date, bits word 16 5, bits word 21 6, offset⟩
  if form == .minute || form == .minuteOffset then return .minute time
  let secondStart := if form.quarterHourOffset then 34 else 28
  let seconds := bits word secondStart 6
  match form.fractionLayout with
  | none => return .second time seconds
  | some (scale, width) =>
    let frac : Fraction := ⟨bits word (secondStart + 6) width, scale⟩
    return .fraction time seconds frac

def ShortForm.fields? (form : ShortForm) (body : Bytes) : Option Fields := do
  let word := littleEndian body
  let year : Int := 1970 + (bits word 0 7 : Int)
  let month := bits word 7 4
  let date : Day := ⟨month, bits word 11 5⟩
  match form with
  | .year => return ⟨year, .year⟩
  | .month => return ⟨year, .month month⟩
  | .day => return ⟨year, .day date⟩
  | form => return ⟨year, ← form.clock? word date⟩

/-- The long form uses one packed word plus a fractional tail when present. -/
def longPayload (size : Nat) : Grammar UInt8 Fields := do
  Grammar.require (size == 2 || size == 3 || size ≥ 6)
  let word := littleEndian (← .take (min 7 size))
  let year : Int := bits word 0 14
  if size == 2 then return ⟨year, .year⟩
  let month := bits word 14 4
  let day := bits word 18 5
  if size == 3 then
    return ⟨year, if day == 0 then .month month else .day ⟨month, day⟩⟩
  let code := bits word 34 12
  let offset := if code == 4095 then .unknown else .known ((code : Int) - 1440)
  let time : Minute := ⟨⟨month, day⟩, bits word 23 5, bits word 28 6, offset⟩
  if size == 6 then return ⟨year, .minute time⟩
  let seconds := bits word 46 6
  if size == 7 then return ⟨year, .second time seconds⟩
  let scale ← flexUInt
  let coefficient ← .span (fun _ => true)
  return ⟨year, .fraction time seconds ⟨littleEndian coefficient, scale⟩⟩

end Silmaril.Formats.IonTimestamp.Binary.V1_1
