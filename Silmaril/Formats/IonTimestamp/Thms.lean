module

public import Silmaril.Formats.IonTimestamp.Text
public import Silmaril.Formats.IonTimestamp.Binary.Defs
import Silmaril.Proofs.Formats.IonTimestamp.Comparison
import Silmaril.Proofs.Formats.IonTimestamp.Grammar
import Silmaril.Proofs.Formats.IonTimestamp.Parsing
import Silmaril.Proofs.Formats.IonTimestamp.Semantics

/-! # Correctness of the standalone Ion timestamp parsers and projections -/

public section

namespace Silmaril.Formats.IonTimestamp

variable {Token α : Type}

/-- The executable reading of a grammar agrees with its relational reading. -/
theorem Grammar.run_eq_some_iff {production : Grammar Token α}
    {input rest : List Token} {value : α} :
    production.run input = some (value, rest) ↔ production.Matches input value rest :=
  Proofs.Formats.IonTimestamp.run_iff

theorem Timestamp.ofUTC_eq_some_iff {fields : Fields} {stamp : Timestamp} :
    Timestamp.ofUTC? fields = some stamp ↔ fields = stamp.utc :=
  Proofs.Formats.IonTimestamp.ofUTC_iff

theorem Timestamp.ofLocal_eq_some_iff {fields : Fields} {stamp : Timestamp} :
    Timestamp.ofLocal? fields = some stamp ↔ stamp.FromLocal fields :=
  Proofs.Formats.IonTimestamp.ofLocal_iff

theorem Text.parsePrefix_eq_some_iff {input rest : List Char} {value : Value} :
    Text.parsePrefix? input = some (value, rest) ↔ Text.Parses input value rest :=
  Proofs.Formats.IonTimestamp.text_prefix_iff

theorem Text.parse_eq_some_iff {input : String} {value : Value} :
    Text.parse? input = some value ↔ Text.Parses input.toList value [] :=
  Proofs.Formats.IonTimestamp.text_exact_iff

theorem Binary.parsePrefix_eq_some_iff {version : Binary.Version} {input rest : Binary.Bytes}
    {value : Value} :
    Binary.parsePrefix? version input = some (value, rest) ↔ Binary.Parses version input value rest :=
  Proofs.Formats.IonTimestamp.binary_prefix_iff

theorem Binary.parse_eq_some_iff {version : Binary.Version} {input : Binary.Bytes}
    {value : Value} :
    Binary.parse? version input = some value ↔ Binary.Parses version input value [] :=
  Proofs.Formats.IonTimestamp.binary_exact_iff

theorem Binary.readWirePrefix_reassemble {version : Binary.Version} {input rest : Binary.Bytes}
    {wire : Binary.Wire} (h : Binary.readWirePrefix? version input = some (wire, rest)) :
    wire.bytes ++ rest = input :=
  Proofs.Formats.IonTimestamp.wire_reassemble h

theorem Fraction.valid_iff (f : Fraction) :
    f.Valid ↔ 0 < f.scale ∧ f.coefficient < 10 ^ f.scale :=
  Proofs.Formats.IonTimestamp.fraction_valid_iff f

/-- Changing coordinates subtracts only the offset, in whole minutes, and
keeps the metadata and sub-minute fields. -/
theorem Timestamp.normalize_preserves {localFields : Fields} {stamp : Timestamp}
    (h : stamp.FromLocal localFields) :
    stamp.utc.epochMinute? =
      localFields.epochMinute?.map (· - localFields.detail.offset.shift) ∧
    stamp.utc.detail.offset = localFields.detail.offset ∧
    stamp.utc.detail.secondOfMinute = localFields.detail.secondOfMinute ∧
    stamp.utc.detail.fraction? = localFields.detail.fraction? ∧
    stamp.utc.detail.precision = localFields.detail.precision :=
  Proofs.Formats.IonTimestamp.normalize_preserves h

theorem Timestamp.instant_exists (stamp : Timestamp) :
    ∃ instant, stamp.instant? = some instant :=
  Proofs.Formats.IonTimestamp.instant_exists stamp

/-- Compare the exact decimal magnitudes by a common denominator. -/
theorem Fraction.compareValue_eq (left right : Fraction) :
    left.compareValue right =
      compare (left.coefficient * 10 ^ right.scale) (right.coefficient * 10 ^ left.scale) :=
  Proofs.Formats.IonTimestamp.fraction_compare left right

theorem Fraction.nanoseconds_eq_some_iff {f : Fraction} {nanos : Nat} :
    f.nanoseconds? = some nanos ↔ nanos * 10 ^ f.scale = f.coefficient * 10 ^ 9 :=
  Proofs.Formats.IonTimestamp.nanoseconds_iff

theorem Timestamp.toUnix_eq_some_iff {stamp : Timestamp} {projection : UnixProjection} :
    stamp.toUnix? = some projection ↔ projection.source = stamp ∧
      ∃ instant nanos, stamp.instant? = some instant ∧
        nanos * 10 ^ instant.fraction.scale = instant.fraction.coefficient * 10 ^ 9 ∧
        projection.time.ticks = instant.seconds * 1000000000 + nanos :=
  Proofs.Formats.IonTimestamp.unix_iff

end Silmaril.Formats.IonTimestamp
