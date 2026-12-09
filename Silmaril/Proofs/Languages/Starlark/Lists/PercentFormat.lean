module

public import Silmaril.Languages.Starlark.Lists.PercentFormat.Operational.Defs
import Silmaril.Languages.Starlark.Binary64.Truncation.Thms
import Silmaril.Languages.Starlark.Binary64.DecimalFormat.Thms
import Silmaril.Languages.Starlark.Binary64.ScientificFormat.Thms
import Silmaril.Languages.Starlark.Binary64.GeneralFormat.Thms
import Silmaril.Languages.Starlark.Functions.Builtins.StringRender.Fragments.Thms
import Silmaril.Proofs.Languages.Starlark.Lists.PercentFormat.Character

public section

namespace Silmaril.Proofs.Languages.Starlark.Lists

open Silmaril.Languages.Starlark.Lists
open Silmaril.Languages.Starlark.Binary64
open Silmaril.Languages.Starlark.Functions.Builtins

private theorem operand_eq {conversion} {value : Value} {out} (ran : PercentIntegerOperands conversion value out) :
    percentIntegerOperand conversion value = out := by
  cases ran with
  | integer => rfl
  | float truncated => simp [percentIntegerOperand, (Silmaril.Languages.Starlark.Binary64.truncatesInt_iff ..).mp truncated]
  | invalid noInt noFloat =>
    cases value with
    | scalar scalar =>
      cases scalar with
      | int => exact (noInt _ rfl).elim
      | float => exact (noFloat _ rfl).elim
      | _ => rfl
    | _ => rfl

private theorem operand_run (conversion : UInt8) (value : Value) :
    PercentIntegerOperands conversion value (percentIntegerOperand conversion value) := by
  cases value with
  | scalar scalar =>
    cases scalar with
    | int => exact .integer _
    | float => exact .float ((Silmaril.Languages.Starlark.Binary64.truncatesInt_iff ..).mpr rfl)
    | _ => exact .invalid (by intro _ h; cases h) (by intro _ h; cases h)
  | _ => exact .invalid (by intro _ h; cases h) (by intro _ h; cases h)

private theorem floatOperand_eq {conversion} {value : Value} {out} (ran : PercentFloatOperands conversion value out) :
    percentFloatOperand conversion value = out := by
  cases ran with
  | float => rfl
  | integer read | overflow read => simp [percentFloatOperand, read]
  | invalid noFloat noInt =>
    cases value with
    | scalar scalar =>
      cases scalar with
      | float => exact (noFloat _ rfl).elim
      | int => exact (noInt _ rfl).elim
      | _ => rfl
    | _ => rfl

private theorem floatOperand_run (conversion : UInt8) (value : Value) :
    PercentFloatOperands conversion value (percentFloatOperand conversion value) := by
  cases value with
  | scalar scalar =>
    cases scalar with
    | float bits => exact .float bits
    | int number =>
      cases read : intToFinite? number with
      | some bits => simpa [percentFloatOperand, read] using PercentFloatOperands.integer (conversion := conversion) read
      | none => simpa [percentFloatOperand, read] using PercentFloatOperands.overflow (conversion := conversion) read
    | _ => exact .invalid (by intro _ h; cases h) (by intro _ h; cases h)
  | _ => exact .invalid (by intro _ h; cases h) (by intro _ h; cases h)

private theorem decimal_eq {byte upper} {value : Value} {out} (ran : DecimalPercents byte upper value out) :
    percentFloat byte upper value = out := by
  cases ran with
  | rendered operand rendered =>
    simp [percentFloat, floatOperand_eq operand, (decimalFloatText_iff ..).mp rendered, Except.map]
  | fault operand => simp [percentFloat, floatOperand_eq operand, Except.map]

private theorem decimal_run (byte : UInt8) (upper : Bool) (value : Value) :
    DecimalPercents byte upper value (percentFloat byte upper value) := by
  have operand := floatOperand_run byte value
  cases read : percentFloatOperand byte value with
  | ok bits =>
    exact decimal_eq (.rendered (read ▸ operand) ((decimalFloatText_iff ..).mpr rfl)) ▸
      DecimalPercents.rendered (read ▸ operand) ((decimalFloatText_iff ..).mpr rfl)
  | error => exact decimal_eq (.fault (read ▸ operand)) ▸ DecimalPercents.fault (read ▸ operand)

private theorem scientific_eq {byte upper} {value : Value} {out} (ran : ScientificPercents byte upper value out) :
    percentScientific byte upper value = out := by
  cases ran with
  | rendered operand rendered =>
    simp [percentScientific, floatOperand_eq operand, (scientificFloatText_iff ..).mp rendered, Except.map]
  | fault operand => simp [percentScientific, floatOperand_eq operand, Except.map]

private theorem scientific_run (byte : UInt8) (upper : Bool) (value : Value) :
    ScientificPercents byte upper value (percentScientific byte upper value) := by
  have operand := floatOperand_run byte value
  cases read : percentFloatOperand byte value with
  | ok =>
    have ran := ScientificPercents.rendered (read ▸ operand) ((scientificFloatText_iff _ upper _).mpr rfl)
    exact scientific_eq ran ▸ ran
  | error => exact scientific_eq (.fault (read ▸ operand)) ▸ ScientificPercents.fault (read ▸ operand)

private theorem general_eq {byte upper} {value : Value} {out} (ran : GeneralPercents byte upper value out) :
    percentGeneral byte upper value = out := by
  cases ran with
  | rendered operand rendered =>
    simp [percentGeneral, floatOperand_eq operand, (generalFloatText_iff ..).mp rendered, Except.map]
  | fault operand => simp [percentGeneral, floatOperand_eq operand, Except.map]

private theorem general_run (byte : UInt8) (upper : Bool) (value : Value) :
    GeneralPercents byte upper value (percentGeneral byte upper value) := by
  have operand := floatOperand_run byte value
  cases read : percentFloatOperand byte value with
  | ok =>
    have ran := GeneralPercents.rendered (read ▸ operand) ((generalFloatText_iff _ upper _).mpr rfl)
    exact general_eq ran ▸ ran
  | error => exact general_eq (.fault (read ▸ operand)) ▸ GeneralPercents.fault (read ▸ operand)

private theorem numeric_eq {byte} {value : Value} {out} (ran : NumericPercents byte value out) :
    percentNumeric byte value = out := by
  cases ran with
  | converted style operand => simp [percentNumeric, style, operand_eq operand]
  | unknown style => simp [percentNumeric, style]

private theorem numeric_run (byte : UInt8) (value : Value) :
    NumericPercents byte value (percentNumeric byte value) := by
  cases style : percentIntegerStyle byte with
  | none => exact numeric_eq (.unknown style) ▸ NumericPercents.unknown style
  | some kind =>
    obtain ⟨_, _⟩ := kind
    have ran := NumericPercents.converted style (operand_run byte value)
    exact numeric_eq ran ▸ ran

private theorem converts_eq {heap byte} {value : Value} {out} (ran : PercentConverts heap value byte out) :
    percentConversion heap byte value = out := by
  cases ran with
  | plain rendered | quoted rendered => exact (rendersFragment_iff ..).mp rendered
  | percent => rfl
  | character rendered =>
    exact congrArg (Except.map FormatFragment.piece) ((percentCharacters_iff ..).mp rendered)
  | decimal notPlain notQuote notPercent notChar style decimal =>
    simp [percentConversion, notPlain, notQuote, notPercent, notChar, style, decimal_eq decimal]
  | scientific notPlain notQuote notPercent notChar fixed style scientific =>
    simp [percentConversion, notPlain, notQuote, notPercent, notChar, fixed, style, scientific_eq scientific]
  | general notPlain notQuote notPercent notChar fixed scientific style general =>
    simp [percentConversion, notPlain, notQuote, notPercent, notChar, fixed, scientific, style, general_eq general]
  | numeric notPlain notQuote notPercent notChar fixed scientific style numeric =>
    simp [percentConversion, notPlain, notQuote, notPercent, notChar, fixed, scientific, style, numeric_eq numeric]

private theorem converts_run (heap : Heap) (byte : UInt8) (value : Value) :
    PercentConverts heap value byte (percentConversion heap byte value) := by
  by_cases plain : byte = 115
  · subst byte
    exact .plain ((rendersFragment_iff ..).mpr rfl)
  · by_cases quoted : byte = 114
    · subst byte
      exact .quoted ((rendersFragment_iff ..).mpr rfl)
    · by_cases percent : byte = 37
      · subst byte; exact .percent
      · by_cases character : byte = 99
        · subst byte
          exact .character ((percentCharacters_iff ..).mpr rfl)
        · cases style : percentDecimalStyle byte with
          | none =>
            cases scientific : percentScientificStyle byte with
            | none =>
              cases general : percentGeneralStyle byte with
              | none =>
                simpa only [percentConversion, ite_eq_right plain, ite_eq_right quoted, ite_eq_right percent,
                  ite_eq_right character, style, scientific, general] using
                  PercentConverts.numeric (heap := heap) plain quoted percent character style scientific general (numeric_run byte value)
              | some upper =>
                simpa only [percentConversion, ite_eq_right plain, ite_eq_right quoted, ite_eq_right percent,
                  ite_eq_right character, style, scientific, general] using
                  PercentConverts.general (heap := heap) plain quoted percent character style scientific general (general_run byte upper value)
            | some upper =>
              simpa only [percentConversion, ite_eq_right plain, ite_eq_right quoted, ite_eq_right percent,
                ite_eq_right character, style, scientific] using
                PercentConverts.scientific (heap := heap) plain quoted percent character style scientific (scientific_run byte upper value)
          | some upper =>
            simpa only [percentConversion, ite_eq_right plain, ite_eq_right quoted, ite_eq_right percent,
              ite_eq_right character, style] using
              PercentConverts.decimal (heap := heap) plain quoted percent character style (decimal_run byte upper value)

private theorem names_eq {heap rhs key out} (ran : PercentNames heap rhs key out) :
    percentNamed heap rhs key = out := by
  cases ran with
  | hit mapping read | miss mapping read => rw [mapping, percentNamed, read]
  | fault mapping read notMissing =>
    rw [mapping, percentNamed, read]
    rename_i error _
    cases error <;> first | rfl | exact (notMissing _ rfl).elim
  | unmapped notDict => cases rhs <;> first | rfl | exact (notDict _ rfl).elim

private theorem names_run (heap : Heap) (rhs : Value) (key : List UInt8) :
    PercentNames heap rhs key (percentNamed heap rhs key) := by
  by_cases mapped : ∃ address, rhs = .dict address
  · obtain ⟨address, rfl⟩ := mapped
    cases read : readDict address (Value.ofStringBytes key.toArray) { heap := heap } with
    | ok => exact names_eq (.hit rfl read) ▸ PercentNames.hit rfl read
    | error error reached =>
      by_cases miss : ∃ operand, error = .missingKey operand
      · obtain ⟨_, rfl⟩ := miss
        exact names_eq (.miss rfl read) ▸ PercentNames.miss rfl read
      · have other : ∀ operand, error ≠ .missingKey operand := fun operand h => miss ⟨operand, h⟩
        exact names_eq (.fault rfl read other) ▸ PercentNames.fault rfl read other
  · have unmapped : ∀ address, rhs ≠ .dict address := fun address h => mapped ⟨address, h⟩
    exact names_eq (.unmapped unmapped) ▸ PercentNames.unmapped unmapped

private theorem advance_eq {heap rhs args mode byte out} (ran : AdvancesPercent heap rhs args mode byte out) :
    advancePercent heap rhs args mode byte = out := by
  cases ran with
  | literal notPercent => simp [advancePercent, notPercent]
  | missing notPercent notKey => simp [advancePercent, notPercent, notKey]
  | positional notPercent notKey converted =>
    simp [advancePercent, notPercent, notKey, converts_eq converted, Functor.map]
  | keyByte notClose => simp [advancePercent, notClose]
  | keyEnd lookup => simp [advancePercent, names_eq lookup, Functor.map]
  | named converted => simp [advancePercent, converts_eq converted, Functor.map]
  | _ => rfl

private theorem advance_total (heap : Heap) (rhs : Value) (args : List Value) (mode : PercentMode) (byte : UInt8) :
    ∃ out, AdvancesPercent heap rhs args mode byte out := by
  cases mode with
  | literal =>
    by_cases marker : byte = 37
    · subst byte; exact ⟨_, .start⟩
    · exact ⟨_, .literal marker⟩
  | percent =>
    by_cases marker : byte = 37
    · subst byte; exact ⟨_, .escape⟩
    · by_cases key : byte = 40
      · subst byte; exact ⟨_, .keyStart⟩
      · cases args with
        | nil => exact ⟨_, .missing marker key⟩
        | cons value _ => exact ⟨_, .positional marker key (converts_run heap byte value)⟩
  | key reversed =>
    by_cases closes : byte = 41
    · subst byte
      exact ⟨_, .keyEnd (names_run heap rhs reversed.reverse)⟩
    · exact ⟨_, .keyByte closes⟩
  | named value => exact ⟨_, .named (converts_run heap byte value)⟩

private theorem finish_eq {rhs args mode out} (ran : FinishesPercent rhs args mode out) :
    finishPercent rhs args mode = out := by
  cases ran with
  | mapping mapping => simp [finishPercent, mapping, percentMapping]
  | surplus notMapping => cases rhs <;> first | rfl | exact (notMapping _ rfl).elim
  | _ => rfl

private theorem finish_total (rhs : Value) (args : List Value) (mode : PercentMode) :
    ∃ out, FinishesPercent rhs args mode out := by
  cases mode with
  | literal =>
    cases args with
    | nil => exact ⟨_, .exhausted⟩
    | cons =>
      by_cases mapped : ∃ address, rhs = .dict address
      · obtain ⟨_, rfl⟩ := mapped
        exact ⟨_, .mapping rfl⟩
      · exact ⟨_, .surplus fun address h => mapped ⟨address, h⟩⟩
  | percent => cases args <;> first | exact ⟨_, .missing⟩ | exact ⟨_, .incomplete⟩
  | key => exact ⟨_, .incompleteKey⟩
  | named => exact ⟨_, .incompleteNamed⟩

private theorem scan_eq {heap rhs input args mode out} (ran : ScansPercent heap rhs input args mode out)
    (reversed : List FormatFragment) :
    scanPercent heap rhs input args mode reversed = out.map (reversed.reverse ++ ·) := by
  induction ran generalizing reversed with
  | @done args mode finishedOut finished =>
    rw [scanPercent, finish_eq finished]
    cases finishedOut with
    | error => rfl
    | ok result => cases result; simp [Functor.map, Except.map]
  | error step => simp [scanPercent, advance_eq step, bind, Except.bind, Except.map]
  | skip step _ ih => simpa [scanPercent, advance_eq step, bind, Except.bind] using ih reversed
  | @emit byte rest args remaining mode next piece out step _ ih =>
    rw [scanPercent, advance_eq step]
    change scanPercent heap rhs rest remaining next (piece :: reversed) = _
    rw [ih]
    cases out <;> simp [Except.map, List.reverse_cons, List.append_assoc]

private theorem scan_total (heap : Heap) (rhs : Value) (input : List UInt8) (args : List Value)
    (mode : PercentMode) : ∃ out, ScansPercent heap rhs input args mode out := by
  induction input generalizing args mode with
  | nil =>
    obtain ⟨_, finished⟩ := finish_total rhs args mode
    exact ⟨_, .done finished⟩
  | cons byte rest ih =>
    obtain ⟨result, step⟩ := advance_total heap rhs args mode byte
    cases result with
    | error => exact ⟨_, .error step⟩
    | ok transition =>
      obtain ⟨remaining, next, piece⟩ := transition
      obtain ⟨_, ran⟩ := ih remaining next
      cases piece with
      | none => exact ⟨_, .skip step ran⟩
      | some => exact ⟨_, .emit step ran⟩

private theorem arguments_eq {heap rhs out} (ran : PercentArguments heap rhs out) :
    percentArguments heap rhs = out := by
  cases ran with
  | tuple read => exact read
  | single notTuple => cases rhs <;> first | rfl | exact (notTuple _ rfl).elim

private theorem arguments_run (heap : Heap) (rhs : Value) : PercentArguments heap rhs (percentArguments heap rhs) := by
  cases rhs <;> first | exact .tuple rfl | exact .single (by intro _ h; cases h)

private theorem query_eq {heap template rhs out} (ran : PercentFormats heap template rhs out) :
    percentQuery heap template rhs = out := by
  cases ran with
  | argumentsError read => simp [percentQuery, arguments_eq read, bind, Except.bind]
  | scanError read scan =>
    simp [percentQuery, arguments_eq read, scan_eq scan [], Except.map, bind, Except.bind]
  | packed read scan packed =>
    simpa [percentQuery, arguments_eq read, scan_eq scan [], Except.map, bind, Except.bind] using
      (packsFragments_iff ..).mp packed

theorem percentFormats_iff (heap : Heap) (template : Array UInt8) (rhs : Value) (out : Except Error Value) :
    PercentFormats heap template rhs out ↔ percentQuery heap template rhs = out := by
  constructor
  · exact query_eq
  · intro computed
    suffices ∃ result, PercentFormats heap template rhs result by
      obtain ⟨_, ran⟩ := this
      exact ((query_eq ran).symm.trans computed) ▸ ran
    have args := arguments_run heap rhs
    cases unpacked : percentArguments heap rhs with
    | error => exact ⟨_, .argumentsError (unpacked ▸ args)⟩
    | ok values =>
      obtain ⟨result, scanned⟩ := scan_total heap rhs template.toList values .literal
      cases result with
      | error => exact ⟨_, .scanError (unpacked ▸ args) scanned⟩
      | ok pieces => exact ⟨_, .packed (unpacked ▸ args) scanned ((packsFragments_iff pieces _).mpr rfl)⟩

end Silmaril.Proofs.Languages.Starlark.Lists
