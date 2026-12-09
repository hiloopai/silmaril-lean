module

public import Silmaril.Languages.Starlark.Functions.Builtins.StringCaseConversion.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.StringCase.Operational.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists (Outcome State StringCaseConversion)

/-- Missing intervals preserve the scalar. Reached intervals give its exact target code point. -/
inductive MapsSimpleCase (mapping : SimpleCaseMapping) (c : Char) : Char → Prop where
  | identity : (∀ deltas, ¬ unicodeSimpleCaseRanges.HasLabel c.toNat deltas) →
      MapsSimpleCase mapping c c
  | shifted {deltas : SimpleCaseDeltas} {emitted : Char} :
      unicodeSimpleCaseRanges.HasLabel c.toNat deltas →
      (emitted.toNat : Int) = (c.toNat : Int) + deltas.forMapping mapping →
      MapsSimpleCase mapping c emitted

inductive CaseConversionSteps : StringCaseConversion → Bool → Char → Bool → Char → Prop where
  | lower {previous : Bool} {c emitted : Char} :
      MapsSimpleCase .lower c emitted → CaseConversionSteps .lower previous c false emitted
  | upper {previous : Bool} {c emitted : Char} :
      MapsSimpleCase .upper c emitted → CaseConversionSteps .upper previous c false emitted
  | capitalizeFirst {c emitted : Char} :
      MapsSimpleCase .title c emitted → CaseConversionSteps .capitalize false c true emitted
  | capitalizeRest {c emitted : Char} :
      MapsSimpleCase .lower c emitted → CaseConversionSteps .capitalize true c true emitted
  | titleStart {c emitted : Char} {mask : UInt8} :
      MapsSimpleCase .title c emitted → ReadsCaseMask emitted mask →
      CaseConversionSteps .title false c (caseMaskIsCased mask) emitted
  | titleRest {c emitted : Char} {mask : UInt8} :
      MapsSimpleCase .lower c emitted → ReadsCaseMask emitted mask →
      CaseConversionSteps .title true c (caseMaskIsCased mask) emitted

inductive ConvertsCaseScalars (kind : StringCaseConversion) : Bool → List Char → List Char → Prop where
  | done {previous : Bool} : ConvertsCaseScalars kind previous [] []
  | next {previous following : Bool} {c emitted : Char} {rest output : List Char} :
      CaseConversionSteps kind previous c following emitted → ConvertsCaseScalars kind following rest output →
      ConvertsCaseScalars kind previous (c :: rest) (emitted :: output)

inductive StringCaseConversions (state : State) (kind : StringCaseConversion) (text : String) :
    Outcome Lists.Value → Prop where
  | tooLarge {output : List Char} : ConvertsCaseScalars kind false text.toList output →
      Lists.sequenceSizeLimit < (String.ofList output).utf8ByteSize →
      StringCaseConversions state kind text (.error (.sequenceSizeLimit (String.ofList output).utf8ByteSize) state)
  | converted {output : List Char} : ConvertsCaseScalars kind false text.toList output →
      (String.ofList output).utf8ByteSize ≤ Lists.sequenceSizeLimit →
      StringCaseConversions state kind text (.ok (.string (String.ofList output)) state)

end Silmaril.Languages.Starlark.Functions.Builtins
