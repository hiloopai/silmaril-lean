module

import all Init.Data.List.SplitOn.Basic
import all Std.Time.Date.Unit.Weekday
import all Std.Time.Date.Unit.Month
import all Std.Time.Date.Unit.Year

public import Silmaril.Formats.Email.IMF.Wire.Thms
public import Silmaril.Formats.Email.IMF.FieldValues.Examples

/-! # Exact-octet examples of the concrete adapter -/

@[expose] public section

namespace Silmaril.Formats.Email.IMF.Wire.Examples

open FieldValues
open FieldValues.Examples (bytes friday)

theorem boundary_and_fold :
    frame? .ascii .receive (bytes "sUbJeCt: x:y\r\n\tz\r\nX-!\t :\r\n\r\n\r\nY:body") =
      some ⟨[⟨bytes "sUbJeCt", [], bytes " x:y\r\n\tz"⟩, ⟨bytes "X-!", bytes "\t ", []⟩],
        some (bytes "\r\nY:body")⟩ := by decide

theorem absent_empty_and_partial :
    frame? .ascii .modern (bytes "X:\r\n") = some ⟨[⟨[88], [], []⟩], none⟩ ∧
    frame? .ascii .modern (bytes "X:\r\n\r\n") = some ⟨[⟨[88], [], []⟩], some []⟩ ∧
    frame? .ascii .modern (bytes "\r\nhello\r\npartial") = some ⟨[], some (bytes "hello\r\npartial")⟩ :=
  by decide

theorem malformed_boundaries (p : Profile) :
    frame? .ascii p (bytes "\torphan\r\n") = none ∧
    frame? .ascii p (bytes "X:partial") = none ∧
    frame? .ascii p (bytes "X Y:z\r\n") = none ∧
    frame? .ascii p (bytes "X\r\n") = none := by cases p <;> decide

theorem continuation_and_body_profiles :
    frame? .ascii .modern (bytes "X:x\r\n \t\r\n") = none ∧
    (frame? .ascii .receive (bytes "X:x\r\n \t\r\n")).isSome ∧
    frame? .ascii .modern [13, 10, 0, 13, 65, 10] = none ∧
    frame? .ascii .receive [13, 10, 0, 13, 65, 10] = some ⟨[], some [0, 13, 65, 10]⟩ := by decide

set_option maxRecDepth 8192 in
theorem physical_limit :
    (frame? .ascii .modern ((bytes "X:") ++ List.replicate 996 97 ++ [13, 10])).isSome ∧
    frame? .ascii .receive ((bytes "X:") ++ List.replicate 997 97 ++ [13, 10]) = none ∧
    frame? .ascii .modern ([13, 10] ++ List.replicate 999 97) = none := by decide +kernel

theorem encoding_profiles :
    frame? .utf8 .modern (bytes "X:é\r\n") = some ⟨[⟨[88], [], [195, 169]⟩], none⟩ ∧
    frame? .ascii .receive (bytes "X:é\r\n") = none ∧
    frame? .utf8 .receive (bytes "é:x\r\n") = none ∧
    frame? .utf8 .receive [88, 58, 192, 128, 13, 10] = none := by decide

def atom (b : UInt8) : AtomText := ⟨[b], []⟩
def dot (b : UInt8) : Padded (Dotted AtomText) := ⟨none, ⟨atom b, []⟩, none⟩
def word (b : UInt8) : Word := ⟨none, .atom (atom b), none⟩
def space : CFWS := .fws ⟨[32], []⟩
def comment : CFWS := .comments (none, .char none (.plain [99]) (.end_ none)) [] none

def nested : CFWS := .comments
  (none, .nested none (.end_ none) (.char none (.escaped [41]) (.end_ none))) [] none

theorem lexical_leaves :
    (lexicon .ascii).reads .modern .cfws (bytes "(()\\))") [] ∧
    (lexicon .ascii).reads .receive .fws (bytes "\r\n \r\n\t") [] ∧
    (lexicon .ascii).reads .receive .dtext (bytes "\\]") [93] := by
  refine ⟨lexicon_reads_iff.mpr ⟨nested, ?_⟩,
    lexicon_reads_iff.mpr ⟨Folding.mk [] [[32], [9]], ?_⟩,
    lexicon_reads_iff.mpr ⟨Content.escaped [93], ?_⟩⟩ <;> decide

def groupName : DisplayName := ⟨{ word 65 with after := some nested }, [.word (word 66)]⟩

def quotedLocal : LocalPart := .quoted ⟨none,
  ⟨[(none, .plain [97]), (none, .escaped [34]), (some ⟨[32], [[9]]⟩, .plain [98])], none⟩, none⟩

def literalDomain : Domain := .literal ⟨none, ⟨[(none, .plain [120])], none⟩, none⟩

def named : Mailbox := .named (some ⟨word 78, []⟩)
  ⟨none, ⟨none, ⟨quotedLocal, literalDomain⟩⟩, none⟩
def plainBox : Mailbox := .bare ⟨.dotAtom (dot 98), .dotAtom (dot 100)⟩

def team : Address := .group groupName (some (.members ⟨[], named, [.item plainBox]⟩)) none
def groupWire := bytes "A(()\\))B:N<\"a\\\" \r\n\tb\"@[x]>,b@d;"
def groupReading := Message.AddressReading.addressList
  (.group (bytes "A B") [bytes "a\" \tb@[x]", bytes "b@d"]) []

theorem group_modern : address .ascii .modern groupWire groupReading := by
  refine ⟨Or.inr (by decide), .addressList ⟨[], team, []⟩, ?_, ?_, ?_⟩ <;> decide

theorem group_receive : address .ascii .receive groupWire groupReading := address_receive group_modern

/-- Each lexical FWS is individually modern. Their juxtaposition makes
the middle physical line all WSP, a restriction on the complete span. -/
theorem adjacent_word_folds :
    let s := bytes "A\r\n \r\n B<b@d>"
    (¬ ∃ a, address .ascii .modern s a) ∧ address .ascii .receive s (.mailbox (bytes "b@d")) := by
  let gap := CFWS.fws ⟨[], [[32]]⟩
  let name : DisplayName := ⟨{ word 65 with after := some gap },
    [.word { word 66 with before := some gap }]⟩
  constructor
  · rintro ⟨_, ⟨h | h, _⟩⟩
    · contradiction
    · exact (by decide : ¬ modernHeaderLines (splitLines (bytes "A\r\n \r\n B<b@d>"))) h
  · refine ⟨Or.inl rfl, .mailbox (.named (some name)
      ⟨none, ⟨none, ⟨.dotAtom (dot 98), .dotAtom (dot 100)⟩⟩, none⟩), ?_, ?_, ?_⟩ <;> decide

def route : Route := ⟨[none, some comment], .dotAtom (dot 100),
  [(some space, none), (none, some (.dotAtom (dot 101)))]⟩

def oldLocal : LocalPart := .obsolete
  ⟨⟨none, .quoted ⟨[(none, .plain [120])], none⟩, none⟩, [{ word 121 with before := some comment }]⟩
def oldDomain : Domain := .obsolete
  ⟨⟨none, atom 100, some space⟩, [⟨some space, atom 122, none⟩]⟩
def routed : Mailbox := .named none ⟨none, ⟨some route, ⟨oldLocal, oldDomain⟩⟩, none⟩

theorem route_in_return_path :
    returnPath.Reads (lexicon .ascii) .receive
      (bytes "<,(c)@d, ,@e:\"x\".(c)y@d . z>") (some (bytes "x.y@d.z")) := by
  let a : AngleAddr := ⟨none, ⟨some route, ⟨oldLocal, oldDomain⟩⟩, none⟩
  refine ⟨.address (anglePiece .ascii a).lexeme, by decide, ⟨Or.inl rfl, ?_⟩, by decide⟩
  intro c hc
  simp [returnPath, Path.surface, Surface.lex] at hc
  subst c
  exact lexicon_reads_iff.mpr ⟨a, by decide⟩

def oldGroup : Address := .group ⟨word 65, [.period, .space comment, .word (word 66)]⟩
  (some (.emptySlots none [some comment] (some space))) none

theorem obsolete_list_and_route :
    address .ascii .receive (bytes ",<,(c)@d, ,@e:\"x\".(c)y@d . z>,(c),A.(c)B:,(c), ;,")
      (.addressList (.mailbox (bytes "x.y@d.z")) [.group (bytes "A. B") []]) := by
  refine ⟨Or.inl rfl, .addressList ⟨[none], .mailbox routed,
    [.empty (some comment), .item oldGroup, .empty none]⟩, ?_, ?_, ?_⟩ <;> decide

theorem comma_only_rejected (p : Profile) (a : Message.AddressReading) :
    ¬ address .ascii p (bytes " , , ") a :=
  fun h => (by decide : ¬ (64 ∈ bytes " , , " ∨ 58 ∈ bytes " , , ")) (address_delimiter h)

def utf8Mailbox : Mailbox := .bare ⟨.dotAtom ⟨none, ⟨⟨[195, 169], []⟩, []⟩, none⟩,
  .dotAtom ⟨none, ⟨⟨[228, 190, 139], []⟩, [⟨[116], [[101], [115], [116]]⟩]⟩, none⟩⟩

theorem literal_utf8_address :
    address .utf8 .modern (bytes "é@例.test") (.mailbox (bytes "é@例.test")) := by
  refine ⟨Or.inr (by decide), .mailbox utf8Mailbox, ?_, ?_, ?_⟩ <;> decide

def author : SimpleAddress := ⟨⟨bytes "a", [bytes "b"]⟩, ⟨bytes "example", [bytes "org"]⟩⟩

theorem simple_reader :
    readSimpleAddress? (bytes "a.b@example.org") = some author ∧
    readSimpleAddress? (bytes "a..b@example.org") = none ∧
    readSimpleAddress? (bytes "a@b@c") = none ∧ readSimpleAddress? (bytes "@d") = none := by decide +kernel

def simpleWire := bytes "Date: Fri, 21 Nov 1997 09:55:06 -0600\r\nFrom:a.b@example.org\r\n\r\nbody"
def simpleReading := Message.simple friday.surface.bytes (bytes "a.b@example.org")
  (bytes "a.b@example.org") friday (some (bytes "body"))

theorem simple_message :
    Message.Reads grammar .modern .rfc5322 simpleWire simpleReading ∧ simpleReading.Interpretable :=
  generate_sound .rfc5322 (d := friday) (a := author) (body := some (bytes "body")) (by
    simp only [generateMessage?]
    split
    · rfl
    · rename_i h
      exact False.elim (h (by decide +kernel)))

theorem invalid_message_body : (generateMessage? friday author (some [0])).isNone := by decide +kernel

/-- A complete printable message with a valid Date, an obsolete route and
a pre-colon tab. The negative ranges over every possible modern reading. -/
def oldDateField : Message.Header := ⟨⟨bytes "Date", [], friday.surface.bytes⟩, friday⟩
def oldFromField : Message.Header := ⟨⟨bytes "fRoM", [9], (routed.piece .ascii).source⟩,
  Message.AddressReading.mailboxList (bytes "x.y@d.z") []⟩
def legacy : Message.Reading := ⟨.obsolete [oldDateField, oldFromField], some []⟩
def legacyWire := bytes ("Date: Fri, 21 Nov 1997 09:55:06 -0600\r\nfRoM\t:" ++
  "<,(c)@d, ,@e:\"x\".(c)y@d . z>\r\n\r\n")

theorem legacy_received (e : Message.Edition) : Message.Reads grammar .receive e legacyWire legacy := by
  refine ⟨by decide, by change framed .ascii .receive _; decide, rfl, ?_⟩
  intro h mem
  simp [legacy, Message.Layout.headers] at mem
  rcases mem with rfl | rfl
  · exact ⟨by decide, ⟨rfl, by decide⟩, rfl, rfl, simple_date (by decide +kernel) _⟩
  · refine ⟨by decide, ⟨rfl, by decide⟩, rfl, Or.inl rfl, .mailboxList ⟨[], routed, []⟩,
      ?_, ?_, rfl⟩ <;> decide

theorem legacy_modern_rejected (e : Message.Edition) : ¬ Message.Accepts grammar .modern e legacyWire := by
  rintro ⟨r, hr⟩
  have hf := reads_frame hr
  rw [show frame? .ascii .modern legacyWire = none by decide] at hf
  contradiction

def badFrom : Message.RawField := ⟨bytes "From", [], bytes " , , "⟩

theorem malformed_from_message (p : Profile) (e : Message.Edition) :
    ¬ Message.Accepts grammar p e (bytes "From: , , \r\n") := by
  rintro ⟨r, hr⟩
  have frame := reads_scan hr
  rw [show scan (bytes "From: , , \r\n") = some ⟨[badFrom], none⟩ by decide] at frame
  have mem : badFrom ∈ r.frame.fields := by rw [← Option.some.inj frame]; simp
  obtain ⟨w, h⟩ := Message.header_of_reads hr mem
  exact comma_only_rejected p w h.2.2.2

end Silmaril.Formats.Email.IMF.Wire.Examples
