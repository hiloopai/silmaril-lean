module

import all Std.Time.Date.Unit.Weekday
import all Std.Time.Date.Unit.Month
import all Std.Time.Date.Unit.Year
public import Silmaril.Formats.Email.IMF.FieldValues.Thms

/-! # Checked complete-body examples with a finite lexical adapter

Each entry below denotes exactly the displayed span. The fixture supplies
only the shared terminals needed here. The field witnesses build and check the
composite bodies, including punctuation, without consulting a table of fields.
-/

@[expose] public section

namespace Silmaril.Formats.Email.IMF.FieldValues.Examples

def bytes (s : String) : Octets := s.toUTF8.data.toList

def lexeme (s value : String) : Lexeme := ⟨bytes s, bytes value⟩

def lexicon : Lexicon where
  modern k s v := match k with
    | .vchar => False
    | .fws => s ∈ [bytes " ", bytes "\r\n "] ∧ v = []
    | .cfws => s ∈ [bytes " ", bytes "(c)"] ∧ v = []
    | .dotAtomText => s ∈ [bytes "a", bytes "d"] ∧ v = s
    | .dtext => s = bytes "X" ∧ v = s
    | .word => (s, v) ∈ [(bytes "old", bytes "old"), (bytes " from ", bytes "from")]
    | .localPart => s = bytes "\"x y\"" ∧ v = bytes "x y"
    | .domain => (s, v) ∈ [(bytes "(c)d", bytes "d"), (bytes "d", bytes "d")]
    | .addrSpec => s = bytes "a@d" ∧ v = s
    | .angleAddr => s = bytes "<a@d>" ∧ v = bytes "a@d"
  extra k s v := k = .fws ∧ s = bytes "\r\n \r\n " ∧ v = []

private instance (p : Profile) (k : Terminal) (s v : Octets) :
    Decidable (lexicon.reads p k s v) := by
  cases k <;> unfold Lexicon.reads lexicon <;> dsimp <;> infer_instance

private instance (s : Surface) (p : Profile) : Decidable (s.Valid lexicon p) := by
  unfold Surface.Valid
  infer_instance

def pair (a b : Fin 10) : PairDigits := ⟨[a, b], Nat.le_refl 2, rfl⟩

def clock (a b : Fin 10) : ClockToken := ⟨pair a b, .modern () ()⟩

/-- Appendix A.1.1. All examples include any space immediately after the colon. -/
def friday : DateTime where
  weekday := some ⟨.friday, ⟨bytes "Fri", by decide⟩, .modern (some [32]) ()⟩
  day := ⟨⟨[2, 1], by decide, by decide⟩, .modern (some [32]) [32]⟩
  month := ⟨10, ⟨bytes "Nov", by decide⟩⟩
  year := .modern [32] ⟨[1, 9, 9, 7], by decide, by decide⟩ [32]
  hour := clock 0 9
  minute := clock 5 5
  second := some (clock 0 6)
  zone := .numeric [32] true (pair 0 6) (pair 0 0)
  trailing := none

def fridayValue : MailDate.DateTime :=
  ⟨some .friday, ⟨1997, 11, 21⟩, ⟨9, 55, some 6⟩, .numeric (-360)⟩

theorem appendix_a11 :
    dateTime.Reads lexicon .modern (bytes " Fri, 21 Nov 1997 09:55:06 -0600") fridayValue :=
  ⟨friday, by decide, by decide, by decide +kernel⟩

/-- Appendix A.6.2. The space before GMT uses verified EID 6639. -/
def oldDate : DateTime :=
  { friday with
    weekday := none
    year := .obsolete (some [32]) ⟨[9, 7], by decide, by decide⟩ (some [32])
    zone := .named (some [32]) .gmt ⟨bytes "GMT", by decide⟩ }

theorem appendix_a62 :
    dateTime.Reads lexicon .receive (bytes " 21 Nov 97 09:55:06 GMT")
      { fridayValue with weekday := none, zone := .named .gmt } :=
  ⟨oldDate, by decide, by decide, by decide +kernel⟩

theorem appendix_a62_no_modern_witness (L : Lexicon) :
    ¬ dateTime.Syntax L .modern (bytes " 21 Nov 97 09:55:06 GMT") :=
  fun h => (by decide : ¬ ((43 : UInt8) ∈ bytes " 21 Nov 97 09:55:06 GMT" ∨
    (45 : UInt8) ∈ bytes " 21 Nov 97 09:55:06 GMT")) (modern_date_sign h)

def shortYear (digits : List (Fin 10)) (h : 2 ≤ digits.length) :=
  YearToken.obsolete none ⟨digits, h, rfl⟩ none

theorem year_width_and_pivot : (([shortYear [4, 9] (by decide), shortYear [5, 0] (by decide),
    shortYear [0, 4, 9] (by decide), shortYear [0, 0, 4, 9] (by decide)]).map YearToken.year)
    = [2049, 1950, 1949, 49] := by decide

/-- Compact obsolete date with CFWS around the hour, unpadded separators,
case-insensitive month and military zone, omitted seconds and a trailing comment. -/
def compact : DateTime :=
  { oldDate with
    day := ⟨⟨[1], by decide, by decide⟩, .obsolete none none⟩
    month := ⟨0, ⟨bytes "jAn", by decide⟩⟩
    year := shortYear [1, 0, 4] (by decide)
    hour := ⟨pair 0 7, .obsolete (some (bytes "(c)")) (some (bytes "(c)"))⟩
    second := none
    zone := .military none ⟨122, by decide⟩
    trailing := some (bytes "(c)") }

theorem compact_date : dateTime.Reads lexicon .receive (bytes "1jAn104(c)07(c):55z(c)")
    ⟨none, ⟨2004, 1, 1⟩, ⟨7, 55, none⟩, .unknownLocalOffset⟩ :=
  ⟨compact, by decide, by decide, by decide +kernel⟩

theorem military_j_excluded : MilitaryLetter 74 = false ∧ MilitaryLetter 106 = false := by decide

def wrongWeekday : DateTime :=
  { friday with weekday := some ⟨.monday, ⟨bytes "Mon", by decide⟩, .modern (some [32]) ()⟩ }

theorem mismatched_weekday_syntax : dateTime.Syntax lexicon .modern (bytes " Mon, 21 Nov 1997 09:55:06 -0600") :=
  ⟨wrongWeekday, by decide, by decide⟩

theorem mismatched_weekday_value : wrongWeekday.interpret? = none := by decide +kernel

theorem mismatched_weekday_no_read : ¬ dateTime.Reads lexicon .receive (bytes " Mon, 21 Nov 1997 09:55:06 -0600")
    { fridayValue with weekday := some .monday } :=
  fun h => (by decide +kernel : ¬ ({ fridayValue with weekday := some .monday }).Valid) (dateTime_reads_valid h)

def badZone : DateTime := { friday with zone := .numeric [32] false (pair 0 0) (pair 6 0) }

theorem bad_zone_syntax : dateTime.Syntax lexicon .modern (bytes " Fri, 21 Nov 1997 09:55:06 +0060") :=
  ⟨badZone, by decide, by decide⟩

theorem bad_zone_minute : badZone.interpret? = none := by decide

theorem invalid_day_of_month : ({ friday with weekday := none, day := ⟨⟨[3, 1], by decide, by decide⟩,
    .modern none [32]⟩ }).interpret? = none := by decide

theorem leap_minute :
    let leap := { friday with hour := clock 1 7, minute := clock 5 9, second := some (clock 6 0) }
    leap.interpret? = some { fridayValue with time := ⟨17, 59, some 60⟩ } ∧
    ({ leap with minute := clock 5 8 }).interpret? = none := by decide +kernel

theorem numeric_offsets : (ZoneToken.numeric [32] true (pair 0 0) (pair 0 0)).interpret? = some .unknownLocalOffset ∧
    (ZoneToken.numeric [32] false (pair 9 9) (pair 5 9)).interpret? = some (.numeric 5999) := by decide

def idA : MsgId := ⟨none, .dotAtom (bytes "a"), .dotAtom (bytes "d"), none⟩
def idBracket : MsgId := ⟨none, .dotAtom (bytes "a"), .literal [lexeme "X" "X"], none⟩
def idOld : MsgId := ⟨none, .obsolete (lexeme "\"x y\"" "x y"), .obsolete (lexeme "(c)d" "d"), none⟩

theorem no_fold_literal : messageId.Reads lexicon .modern (bytes "<a@[X]>") ⟨bytes "a", bytes "[X]"⟩ :=
  ⟨idBracket, by decide, by decide, rfl⟩

theorem quoted_id : messageId.Reads lexicon .receive (bytes "<\"x y\"@(c)d>") ⟨bytes "x y", bytes "d"⟩ :=
  ⟨idOld, by decide, by decide, rfl⟩

theorem quoted_id_no_modern_witness : ¬ messageId.Syntax lexicon .modern (bytes "<\"x y\"@(c)d>") := fun h => by
  obtain ⟨left, ⟨hs, _⟩, hf⟩ := modern_id_left h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl <;> revert hf <;> decide

theorem missing_at_rejected (L : Lexicon) : ¬ messageId.Syntax L .receive (bytes "<a.d>") :=
  fun h => (by decide : ¬ (64 : UInt8) ∈ bytes "<a.d>") (msg_id_at h)

def oldPhrase : Phrase := .obsolete (lexeme "old" "old") [.period, .space (bytes "(c)")]

theorem modern_id_list : references.Reads lexicon .modern (bytes "<a@d><a@[X]>") [idA.identifier, idBracket.identifier] :=
  ⟨.ids idA [idBracket], by decide, by decide, rfl⟩

theorem mixed_reply_list : references.Reads lexicon .receive (bytes "<a@d>old.(c)<a@[X]>")
    [idA.identifier, idBracket.identifier] :=
  ⟨.obsolete [.id idA, .phrase oldPhrase, .id idBracket], by decide, by decide, rfl⟩

theorem empty_receive_list : references.Reads lexicon .receive [] [] := ⟨.obsolete [], rfl, by decide, rfl⟩
theorem empty_modern_list_rejected (L : Lexicon) : ¬ references.Reads L .modern [] [] := fun h => modern_references_nonempty h rfl

theorem null_path_cfws : returnPath.Reads lexicon .modern (bytes " <(c)> ") none :=
  ⟨.empty (some [32]) (some (bytes "(c)")) (some [32]), by decide, by decide, rfl⟩

theorem address_path : returnPath.Reads lexicon .modern (bytes "<a@d>") (some (bytes "a@d")) :=
  ⟨.address (lexeme "<a@d>" "a@d"), by decide, by decide, rfl⟩

/-- EID 3979 CFWS alone is permitted before the semicolon. -/
theorem stamped_cfws : received.Reads lexicon .modern (bytes "(c); Fri, 21 Nov 1997 09:55:06 -0600")
    ⟨[], some fridayValue⟩ :=
  ⟨.stamped (.empty (some (bytes "(c)"))) friday, by decide, by decide, by decide +kernel⟩

def fromDomain : ReceivedTokens :=
  .tokens ⟨.word, lexeme " from " "from"⟩ [⟨.domain, lexeme "d" "d"⟩]

theorem stamped_tokens : received.Reads lexicon .modern (bytes " from d; Fri, 21 Nov 1997 09:55:06 -0600")
    ⟨[(.word, bytes "from"), (.domain, bytes "d")], some fridayValue⟩ :=
  ⟨.stamped fromDomain friday, by decide, by decide, by decide +kernel⟩

theorem address_tokens :
    received.Reads lexicon .modern (bytes "a@d<a@d>; Fri, 21 Nov 1997 09:55:06 -0600")
      ⟨[(.addrSpec, bytes "a@d"), (.angleAddr, bytes "a@d")], some fridayValue⟩ :=
  ⟨.stamped (.tokens ⟨.addrSpec, lexeme "a@d" "a@d"⟩ [⟨.angleAddr, lexeme "<a@d>" "a@d"⟩]) friday,
    by decide, by decide, by decide +kernel⟩

theorem unstamped_tokens : received.Reads lexicon .receive (bytes " from d") ⟨[(.word, bytes "from"), (.domain, bytes "d")], none⟩ :=
  ⟨.obsolete fromDomain, by decide, by decide, rfl⟩

theorem unstamped_cfws : received.Reads lexicon .receive (bytes "(c)") ⟨[], none⟩ :=
  ⟨.obsolete (.empty (some (bytes "(c)"))), by decide, by decide, rfl⟩

theorem unstamped_no_modern_witness (L : Lexicon) : ¬ received.Syntax L .modern (bytes " from d") :=
  fun h => (by decide : ¬ (59 : UInt8) ∈ bytes " from d") (modern_received_semicolon h)

theorem modern_keywords : keywords.Reads lexicon .modern (bytes "old,old") [bytes "old", bytes "old"] :=
  let phrase := Phrase.words (lexeme "old" "old") []
  ⟨.phrases phrase [phrase], rfl, by decide, rfl⟩

theorem null_keyword_slots : keywords.Reads lexicon .receive (bytes ",old.(c),,(c),") [bytes "old.(c)"] :=
  ⟨.obsolete (.empty none) [.phrase oldPhrase, .empty none, .empty (some (bytes "(c)")), .empty none],
   by decide, by decide, rfl⟩

theorem folded_unstructured : unstructured.Reads lexicon .modern (bytes "\r\n X\t") (bytes "\r\n X\t") :=
  ⟨.modern [(some (bytes "\r\n "), ⟨88, by decide⟩)] [⟨9, by decide⟩], by decide, by decide, rfl⟩

/-- EIDs 1905 and 1908. A bare LF, CR before NUL, repeated folds and a final CR. -/
theorem obsolete_controls : unstructured.Reads lexicon .receive [10, 13, 0, 13, 10, 32, 13, 10, 32, 13]
    [10, 13, 0, 13, 10, 32, 13, 10, 32, 13] :=
  ⟨.obsolete [.lineFeeds 0, .text 1 (.text ⟨0, by decide⟩) [.space (bytes "\r\n \r\n ")]] 1,
    by decide, by decide, rfl⟩

theorem control_classes :
    vchar 0 = false ∧ obsUtext 0 = true ∧ obsUtext 127 = true ∧
    obsUtext 13 = false ∧ obsUtext 10 = false ∧ obsUtext 128 = false := by decide

theorem message_id_span : messageId.ReadsAt lexicon .modern (bytes "Message-ID:<a@d>\r\n") 11 16 idA.identifier :=
  ⟨by decide, by decide, idA, by decide, by decide, rfl⟩

theorem truncated_span_rejected : ¬ messageId.ReadsAt lexicon .modern (bytes "Message-ID:<a@d>\r\n") 11 19 idA.identifier :=
  fun h => (by decide : ¬ 19 ≤ (bytes "Message-ID:<a@d>\r\n").length) h.2.1

end Silmaril.Formats.Email.IMF.FieldValues.Examples
