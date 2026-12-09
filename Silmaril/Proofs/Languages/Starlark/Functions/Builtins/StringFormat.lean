module

public import Silmaril.Languages.Starlark.Functions.Builtins.StringFormat.Operational.Defs
import Silmaril.Languages.Starlark.Functions.Builtins.StringRender.Fragments.Thms

public section

namespace Silmaril.Proofs.Languages.Starlark.Functions.Builtins

open Silmaril.Languages.Starlark.Functions
open Silmaril.Languages.Starlark.Functions.Builtins
open Silmaril.Languages.Starlark.Lists

private theorem position_eq {args index next out} (ran : FormatPositions args index next out) :
    formatPositional args index next = out := by
  cases ran <;> simp_all [formatPositional]

private theorem position_run (args index next) :
    FormatPositions args index next (formatPositional args index next) := by
  cases read : args.positional[index]? with
  | none => simpa [formatPositional, read] using FormatPositions.miss (next := next) read
  | some => simpa [formatPositional, read] using FormatPositions.hit (next := next) read

private theorem named_eq {args name out} (ran : FormatNames args name out) :
    formatNamed args name = out := by
  cases ran with
  | hit found => rw [formatNamed, found]
  | «attribute» found attr => rw [formatNamed, found]; simp only [attr, ite_true]
  | element found attr elem => rw [formatNamed, found]; simp only [attr, elem, Bool.false_eq_true, ite_false, ite_true]
  | nested found attr elem nested => rw [formatNamed, found]; simp only [attr, elem, nested, Bool.false_eq_true, ite_false, ite_true]
  | miss found attr elem nested => rw [formatNamed, found]; simp only [attr, elem, nested, Bool.false_eq_true, ite_false]

private theorem named_run (args name) : FormatNames args name (formatNamed args name) := by
  cases found : args.keywords.find? (fun entry => entry.1.toUTF8.data.toList == name) with
  | some entry =>
    rcases entry with ⟨key, value⟩
    exact named_eq (.hit found) ▸ FormatNames.hit found
  | none =>
    cases attr : name.contains 46
    · cases elem : name.contains 91
      · cases nested : name.contains 123
        · exact named_eq (.miss found attr elem nested) ▸ FormatNames.miss found attr elem nested
        · exact named_eq (.nested found attr elem nested) ▸ FormatNames.nested found attr elem nested
      · exact named_eq (.element found attr elem) ▸ FormatNames.element found attr elem
    · exact named_eq (.attribute found attr) ▸ FormatNames.attribute found attr

private theorem selection_eq {args numbering name out} (ran : SelectsFormat args numbering name out) :
    selectFormat args numbering name = out := by
  cases ran with
  | first ran | next ran => exact position_eq ran
  | automaticAfterManual => rfl
  | manualAfterAutomatic decimal => simp [selectFormat, decimal]
  | manual policy decimal ran =>
    rcases policy with rfl | rfl <;> simp [selectFormat, decimal, position_eq ran]
  | named decimal ran => simp [selectFormat, decimal, named_eq ran, Functor.map]

private theorem selection_run (args numbering name) :
    SelectsFormat args numbering name (selectFormat args numbering name) := by
  cases name with
  | nil =>
    cases numbering with
    | unused => exact .first (position_run ..)
    | manual => exact .automaticAfterManual
    | automatic => exact .next (position_run ..)
  | cons first rest =>
    cases decimal : formatDecimal (first :: rest) 0 with
    | none => simpa [selectFormat, decimal, Functor.map] using
        SelectsFormat.named (numbering := numbering) decimal (named_run ..)
    | some index =>
      cases numbering with
      | unused => simpa [selectFormat, decimal] using SelectsFormat.manual (Or.inl rfl) decimal (position_run ..)
      | manual => simpa [selectFormat, decimal] using SelectsFormat.manual (Or.inr rfl) decimal (position_run ..)
      | automatic => simpa [selectFormat, decimal] using SelectsFormat.manualAfterAutomatic decimal

private theorem field_eq {heap : Heap} {args : Actual} {numbering : FormatNumbering} {body : List UInt8}
    {out : Except Error (FormatNumbering × FormatFragment)}
    (ran : FormatsField heap args numbering (parseFormatField body) out) :
    formatField heap args numbering body = out := by
  cases ran with
  | badSelection h => simp [formatField, selection_eq h, bind, Except.bind]
  | badSpec h spec =>
    simp [formatField, selection_eq h, bind, Except.bind, spec]
  | badConversion h spec plain quoted =>
    simp [formatField, selection_eq h, bind, Except.bind, spec, beq_iff_eq, plain, quoted]
  | plain h spec conv rendered | quoted h spec conv rendered =>
    simp [formatField, selection_eq h, bind, Except.bind, spec, conv, (rendersFragment_iff ..).mp rendered, Functor.map]

private theorem field_total (heap : Heap) (args : Actual) (numbering : FormatNumbering) (field : FormatField) :
    ∃ out, FormatsField heap args numbering field out := by
  have ran := selection_run args numbering field.name
  cases selected : selectFormat args numbering field.name with
  | error => exact ⟨_, .badSelection (selected ▸ ran)⟩
  | ok result =>
    obtain ⟨next, value⟩ := result
    by_cases spec : field.specification = []
    · by_cases plain : field.conversion = [115]
      · exact ⟨_, .plain (selected ▸ ran) spec plain ((rendersFragment_iff ..).mpr rfl)⟩
      · by_cases quoted : field.conversion = [114]
        · exact ⟨_, .quoted (selected ▸ ran) spec quoted ((rendersFragment_iff ..).mpr rfl)⟩
        · exact ⟨_, .badConversion (selected ▸ ran) spec plain quoted⟩
    · exact ⟨_, .badSpec (selected ▸ ran) spec⟩

private theorem advanceField_eq {heap : Heap} {args : Actual} {numbering : FormatNumbering} {reversed : List UInt8}
    {byte : UInt8} {out : Except Error FormatTransition}
    (ran : AdvancesFormatField heap args numbering reversed byte out) :
    advanceFormatField heap args numbering reversed byte = out := by
  cases ran with
  | takeByte different => simp [advanceFormatField, beq_iff_eq, different]
  | close field => simp [advanceFormatField, field_eq field, Functor.map]

private theorem advanceField_total (heap : Heap) (args : Actual) (numbering : FormatNumbering)
    (reversed : List UInt8) (byte : UInt8) : ∃ out, AdvancesFormatField heap args numbering reversed byte out := by
  by_cases closes : byte = 125
  · subst byte
    obtain ⟨_, ran⟩ := field_total heap args numbering (parseFormatField reversed.reverse)
    exact ⟨_, .close ran⟩
  · exact ⟨_, .takeByte closes⟩

private theorem advance_eq {heap : Heap} {args : Actual} {numbering : FormatNumbering} {mode : FormatMode}
    {byte : UInt8} {out : Except Error FormatTransition}
    (ran : AdvancesFormat heap args numbering mode byte out) : advanceFormat heap args numbering mode byte = out := by
  cases ran with
  | literal noOpen noClose => simp [advanceFormat, beq_iff_eq, noOpen, noClose]
  | startField noOpen field => simp [advanceFormat, beq_iff_eq, noOpen, advanceField_eq field]
  | field field => exact advanceField_eq field
  | badClose noClose => simp [advanceFormat, beq_iff_eq, noClose]
  | _ => rfl

private theorem advance_total (heap : Heap) (args : Actual) (numbering : FormatNumbering)
    (mode : FormatMode) (byte : UInt8) : ∃ out, AdvancesFormat heap args numbering mode byte out := by
  cases mode with
  | literal =>
    by_cases openBrace : byte = 123
    · subst byte; exact ⟨_, .openBrace⟩
    · by_cases closeBrace : byte = 125
      · subst byte; exact ⟨_, .closeBrace⟩
      · exact ⟨_, .literal openBrace closeBrace⟩
  | openBrace =>
    by_cases escape : byte = 123
    · subst byte; exact ⟨_, .openEscape⟩
    · obtain ⟨_, field⟩ := advanceField_total heap args numbering [] byte
      exact ⟨_, .startField escape field⟩
  | closeBrace =>
    by_cases escape : byte = 125
    · subst byte; exact ⟨_, .closeEscape⟩
    · exact ⟨_, .badClose escape⟩
  | field reversed =>
    obtain ⟨_, field⟩ := advanceField_total heap args numbering reversed byte
    exact ⟨_, .field field⟩

private theorem scan_eq {heap : Heap} {args : Actual} {input : List UInt8} {numbering : FormatNumbering}
    {mode : FormatMode} {out : Except Error (List FormatFragment)}
    (ran : ScansFormat heap args input numbering mode out) (reversed : List FormatFragment) :
    scanFormat heap args input numbering mode reversed = out.map (reversed.reverse ++ ·) := by
  induction ran generalizing reversed with
  | @done numbering mode => cases mode <;> simp [scanFormat, finishFormat, Functor.map, Except.map]
  | error step => simp [scanFormat, advance_eq step, bind, Except.bind, Except.map]
  | skip step _ ih => simpa [scanFormat, advance_eq step, bind, Except.bind] using ih reversed
  | @emit byte rest numbering next mode after piece out step _ ih =>
    rw [scanFormat, advance_eq step]
    change scanFormat heap args rest next after (piece :: reversed) = _
    rw [ih]
    cases out <;> simp [Except.map, List.reverse_cons, List.append_assoc]

private theorem scan_total (heap : Heap) (args : Actual) (input : List UInt8) (numbering : FormatNumbering)
    (mode : FormatMode) : ∃ out, ScansFormat heap args input numbering mode out := by
  induction input generalizing numbering mode with
  | nil => exact ⟨_, .done⟩
  | cons byte rest ih =>
    obtain ⟨result, step⟩ := advance_total heap args numbering mode byte
    cases result with
    | error => exact ⟨_, .error step⟩
    | ok pair =>
      obtain ⟨next, after, piece⟩ := pair
      obtain ⟨_, ran⟩ := ih next after
      cases piece with
      | none => exact ⟨_, .skip step ran⟩
      | some => exact ⟨_, .emit step ran⟩

private theorem format_eq {heap : Heap} {template : Array UInt8} {args : Actual} {out : Except Error Value}
    (ran : Formats heap template args out) : formatQuery heap template args = out := by
  cases ran with
  | failed scanned =>
    simp [formatQuery, scan_eq scanned [], Except.map, bind, Except.bind]
  | packed scanned packed =>
    simpa [formatQuery, scan_eq scanned [], Except.map, bind, Except.bind] using
      (packsFragments_iff ..).mp packed

theorem formats_iff_formatQuery (heap : Heap) (template : Array UInt8) (args : Actual) (out : Except Error Value) :
    Formats heap template args out ↔ formatQuery heap template args = out := by
  constructor
  · exact format_eq
  · intro computed
    suffices ∃ result, Formats heap template args result by
      obtain ⟨_, ran⟩ := this
      exact ((format_eq ran).symm.trans computed) ▸ ran
    obtain ⟨result, scanned⟩ := scan_total heap args template.toList .unused .literal
    cases result with
    | error => exact ⟨_, .failed scanned⟩
    | ok pieces => exact ⟨_, .packed scanned ((packsFragments_iff pieces _).mpr rfl)⟩

end Silmaril.Proofs.Languages.Starlark.Functions.Builtins
