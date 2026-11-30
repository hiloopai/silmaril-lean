module

public import Silmaril.Formats.IonTimestamp.Defs
public import Silmaril.Formats.IonTimestamp.Binary.Primitives

/-! # Ion 1.0 timestamp bodies

All encoded calendar and clock components are UTC. The offset is separate.
-/

@[expose] public section

namespace Silmaril.Formats.IonTimestamp.Binary.V1_0

open Silmaril.Formats.IonTimestamp.Binary.Internal

structure Decimal where
  exponent : SignedMagnitude
  coefficient : SignedMagnitude
  deriving DecidableEq, Repr

/-- The mandatory offset field remains visible even at coarse precisions.
The fractional field retains its wire sign and exponent until normalization. -/
structure Payload where
  encodedOffset : SignedMagnitude
  utc : Fields
  fraction : Option Decimal := none
  deriving DecidableEq, Repr

def offset (raw : SignedMagnitude) : Offset :=
  if raw.negative && raw.magnitude == 0 then .unknown else .known raw.value

def payload : Grammar UInt8 Payload := do
  let rawOffset ← varInt
  let year ← varUInt
  let atEnd : Grammar UInt8 Bool := Option.isNone <$> Grammar.peek
  if (← atEnd) then return ⟨rawOffset, ⟨year, .year⟩, none⟩
  let month ← varUInt
  if (← atEnd) then return ⟨rawOffset, ⟨year, .month month⟩, none⟩
  let day ← varUInt
  let date : Day := ⟨month, day⟩
  if (← atEnd) then return ⟨rawOffset, ⟨year, .day date⟩, none⟩
  let hour ← varUInt
  let minute ← varUInt
  let time : Minute := ⟨date, hour, minute, offset rawOffset⟩
  if (← atEnd) then return ⟨rawOffset, ⟨year, .minute time⟩, none⟩
  let seconds ← varUInt
  let utc : Fields := ⟨year, .second time seconds⟩
  if (← atEnd) then return ⟨rawOffset, utc, none⟩
  let exponent ← varInt
  let coefficient ← .span (fun _ => true)
  return ⟨rawOffset, utc, some ⟨exponent, signedInt coefficient⟩⟩

/-- Wire zero at a nonnegative exponent denotes second precision. Negative
zero coefficients normalize to zero, retaining the scale if positive. -/
def Payload.toUTC? (raw : Payload) : Option Fields :=
  match raw.fraction with
  | none => some raw.utc
  | some f =>
    if f.coefficient.value < 0 then none
    else if f.exponent.value < 0 then
      match raw.utc.detail with
      | .second time seconds =>
        let frac : Fraction := ⟨f.coefficient.magnitude, f.exponent.magnitude⟩
        some { raw.utc with detail := .fraction time seconds frac }
      | _ => none
    else if f.coefficient.magnitude == 0 then some raw.utc
    else none

/-- Decimal normalization is determined by the wire exponent and coefficient.
Coarse precision implies unknown offset, regardless of the mandatory wire offset. -/
def Payload.Normalizes (raw : Payload) (utc : Fields) : Prop :=
  match raw.fraction with
  | none => raw.utc = utc
  | some f =>
    (0 ≤ f.exponent.value ∧ f.coefficient.magnitude = 0 ∧ raw.utc = utc) ∨
    (f.exponent.value < 0 ∧ 0 ≤ f.coefficient.value ∧
      ∃ time seconds, raw.utc.detail = .second time seconds ∧
        ⟨raw.utc.year, .fraction time seconds
          ⟨f.coefficient.magnitude, f.exponent.magnitude⟩⟩ = utc)

end Silmaril.Formats.IonTimestamp.Binary.V1_0
