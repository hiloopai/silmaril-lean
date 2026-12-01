module

public import Silmaril.Formats.Email.IMF.FieldValues.Contract
public import Silmaril.Formats.MailDate.Defs

/-! # RFC 5322 §§3.3 and 4.3, with verified EID 6639

The syntax tree retains digit widths, name casing, all whitespace and the
placement of comments. Interpretation checks the zone minute pair before
converting it to a displacement and applies the public civil-date validation.
-/

@[expose] public section

namespace Silmaril.Formats.Email.IMF.FieldValues

open Surface (raw optional fws cfws obs)
open Std.Time (Weekday)

/-- The digits determine both the original ASCII spelling and the value.
An absent upper bound permits arbitrarily many digits, including leading zeros. -/
structure Numeral (min : Nat) (max : Option Nat := none) where
  digits : List (Fin 10)
  enough : min ≤ digits.length
  fits : max.all (digits.length ≤ ·)

def Numeral.bytes {n : Nat} {m : Option Nat} (x : Numeral n m) : Octets :=
  x.digits.map fun d => (48 + d.val).toUInt8

def Numeral.value {n : Nat} {m : Option Nat} (x : Numeral n m) : Nat :=
  x.digits.foldl (fun a d => 10 * a + d.val) 0

abbrev PairDigits := Numeral 2 (some 2)

/-- RFC 5234 §2.3 ASCII case insensitivity for English day, month and zone names. -/
def lowerAscii (b : UInt8) := if 65 ≤ b ∧ b ≤ 90 then b + 32 else b

structure NameSpelling (name : String) where
  bytes : Octets
  matchesName : bytes.map lowerAscii = name.toUTF8.data.toList.map lowerAscii

/-- Modern positions around individual date components. -/
inductive Gap where
  | absent | optionalFws | requiredFws

def Gap.Input : Gap → Type
  | .absent => Unit
  | .optionalFws => Option Octets
  | .requiredFws => Octets

def Gap.surface : (g : Gap) → g.Input → Surface
  | .absent, _ => raw []
  | .optionalFws, x => optional fws x
  | .requiredFws, x => fws x

/-- §4.3 replaces the modern surroundings of the weekday, day or clock
component with optional CFWS on each side. Each component chooses independently. -/
inductive Surround (left right : Gap) where
  | modern (before : left.Input) (after : right.Input)
  | obsolete (before after : Option Octets)

def Surround.around {l r : Gap} (s : Surround l r) (bs : Octets) : Surface :=
  match s with
  | .modern a b => l.surface a ++ raw bs ++ r.surface b
  | .obsolete a b => obs (optional cfws a ++ raw bs ++ optional cfws b)

structure WeekdayToken where
  day : Weekday
  name : NameSpelling (InternetDate.Internal.shortWeekdayName day)
  spaces : Surround .optionalFws .absent

structure DayToken where
  number : Numeral 1 (some 2)
  spaces : Surround .optionalFws .requiredFws

structure MonthToken where
  index : Fin 12
  name : NameSpelling (InternetDate.Internal.monthName (index.val + 1))

inductive YearToken where
  | modern (before : Octets) (number : Numeral 4) (after : Octets)
  | obsolete (before : Option Octets) (number : Numeral 2) (after : Option Octets)

def YearToken.surface : YearToken → Surface
  | .modern a n b => fws a ++ raw n.bytes ++ fws b
  | .obsolete a n b => obs (optional cfws a ++ raw n.bytes ++ optional cfws b)

def YearToken.year : YearToken → Nat
  | .modern _ n _ => n.value
  | .obsolete _ n _ =>
    match n.digits.length with
    | 2 => n.value + (if n.value < 50 then 2000 else 1900)
    | 3 => n.value + 1900
    | _ => n.value

structure ClockToken where
  number : PairDigits
  spaces : Surround .absent .absent

def ClockToken.surface (c : ClockToken) := c.spaces.around c.number.bytes

def zoneName : MailDate.NamedZone → String
  | .ut => "UT" | .gmt => "GMT" | .edt => "EDT" | .est => "EST"
  | .cdt => "CDT" | .cst => "CST" | .mdt => "MDT" | .mst => "MST"
  | .pdt => "PDT" | .pst => "PST"

/-- ASCII A–I, K–Z in either case. J has no military-zone production. -/
def MilitaryLetter (b : UInt8) : Bool :=
  let c := lowerAscii b
  (97 ≤ c && c ≤ 105) || (107 ≤ c && c ≤ 122)

inductive ZoneToken where
  | numeric (before : Octets) (negative : Bool) (hour minute : PairDigits)
  | named (before : Option Octets) (zone : MailDate.NamedZone) (name : NameSpelling (zoneName zone))
  | military (before : Option Octets) (letter : { b : UInt8 // MilitaryLetter b })

def ZoneToken.surface : ZoneToken → Surface
  | .numeric a neg h m => fws a ++ raw ([if neg then 45 else 43] ++ h.bytes ++ m.bytes)
  | .named a _ n => obs (optional fws a ++ raw n.bytes)
  | .military a c => obs (optional fws a ++ raw [c.val])

def ZoneToken.interpret? : ZoneToken → Option MailDate.Zone
  | .numeric _ neg h m => MailDate.numericZone? neg h.value m.value
  | .named _ z _ => some (.named z)
  | .military .. => some .unknownLocalOffset

structure DateTime where
  weekday : Option WeekdayToken
  day : DayToken
  month : MonthToken
  year : YearToken
  hour : ClockToken
  minute : ClockToken
  second : Option ClockToken
  zone : ZoneToken
  trailing : Option Octets

def DateTime.surface (d : DateTime) : Surface :=
  optional (fun w : WeekdayToken => w.spaces.around w.name.bytes ++ raw [44]) d.weekday ++
  d.day.spaces.around d.day.number.bytes ++ raw d.month.name.bytes ++ d.year.surface ++
  d.hour.surface ++ raw [58] ++ d.minute.surface ++
  optional (fun s : ClockToken => raw [58] ++ s.surface) d.second ++
  d.zone.surface ++ optional cfws d.trailing

def DateTime.civil (d : DateTime) (zone : MailDate.Zone) : MailDate.DateTime :=
  ⟨d.weekday.map (·.day), ⟨d.year.year, d.month.index.val + 1, d.day.number.value⟩,
   ⟨d.hour.number.value, d.minute.number.value, d.second.map (·.number.value)⟩, zone⟩

def DateTime.interpret? (d : DateTime) : Option MailDate.DateTime := do
  let z ← d.zone.interpret?
  let v := d.civil z
  if v.Valid then some v else none

/-- Field-body adapter for Date and Resent-Date, and the Received timestamp. -/
def dateTime : Production DateTime MailDate.DateTime := ⟨DateTime.surface, DateTime.interpret?⟩

end Silmaril.Formats.Email.IMF.FieldValues
