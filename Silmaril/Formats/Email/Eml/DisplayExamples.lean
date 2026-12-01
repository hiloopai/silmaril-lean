module

import all Init.Data.List.SplitOn.Basic
import all Std.Time.Date.Unit.Weekday
import all Std.Time.Date.Unit.Month
import all Std.Time.Date.Unit.Year
public import Silmaril.Formats.Email.Eml.Display
public import Silmaril.Formats.Email.Eml.MimeExamples

/-! # Separate display-name, comment and addr-spec observations on one From -/

@[expose] public section

namespace Silmaril.Formats.Email.Eml.DisplayExamples

open IMF IMF.FieldValues Mime
open MimeExamples (bytes field)
open Wire.Examples (oldDateField)

def atom (s : String) : Wire.AtomText := ⟨(bytes s).take 1, ((bytes s).drop 1).map fun b => [b]⟩
def label (s : String) : Wire.Padded (Wire.Dotted Wire.AtomText) := ⟨none, ⟨atom s, []⟩, none⟩

def comment := (bytes "=?us-ascii?Q?note?=").foldr
  (fun b tail => Wire.CommentBody.char none (.plain [b]) tail) (.end_ none)
def phrase : Wire.DisplayName :=
  ⟨⟨none, .atom (atom "=?utf-8?Q?Andr=C3=A9?="), some (.comments (none, comment) [] (some ⟨[32], []⟩))⟩, []⟩
def box : Wire.Mailbox :=
  .named (some phrase) ⟨none, ⟨none, ⟨.dotAtom (label "=?us-ascii?Q?id?="), .dotAtom (label "d")⟩⟩, none⟩
def form := Wire.AddressForm.mailboxList ⟨[], box, []⟩
def fromField : Message.Header := ⟨field "From" "=?utf-8?Q?Andr=C3=A9?=(=?us-ascii?Q?note?=) <=?us-ascii?Q?id?=@d>",
  Message.AddressReading.mailboxList (bytes "=?us-ascii?Q?id?=@d") []⟩
theorem meaning : form.meaning .ascii = Message.AddressReading.mailboxList (bytes "=?us-ascii?Q?id?=@d") [] :=
  by decide +kernel

def reading : Message.Reading := ⟨.current [] [oldDateField, fromField], none⟩
def wire := bytes ("Date: Fri, 21 Nov 1997 09:55:06 -0600\r\n" ++
  "From:=?utf-8?Q?Andr=C3=A9?=(=?us-ascii?Q?note?=) <=?us-ascii?Q?id?=@d>\r\n")

theorem reads : Reads {} wire (.plain reading) := by
  refine .plain ⟨by decide +kernel, (by change Wire.framed .ascii .modern _; decide +kernel),
    ⟨rfl, by decide, by decide +kernel⟩, ?_⟩ ?_ (by decide)
  · intro h mem
    simp [reading, Message.Layout.headers] at mem
    rcases mem with rfl | rfl
    · exact ⟨by decide, ⟨rfl, by decide⟩, rfl, rfl, Wire.simple_date (by decide +kernel) _⟩
    · exact ⟨by decide, ⟨rfl, by decide⟩, rfl, Or.inr (by decide +kernel), form, by decide +kernel,
        by decide +kernel, meaning⟩
  · intro h mem
    simp [reading, Message.Layout.headers] at mem
    rcases mem with rfl | rfl <;> decide +kernel

theorem observed {ds} (h : ds ∈ Display.formRuns .ascii form) :
    Display.At {} wire (.plain reading) fromField ds :=
  .address form reads (by simp [Interpretation.message, reading, Message.Layout.headers])
    (by decide +kernel) (by decide +kernel) meaning h

theorem display_and_address :
    Display.At {} wire (.plain reading) fromField [.text "André"] ∧
    Display.At {} wire (.plain reading) fromField [.text "note"] ∧
    fromField.addresses? = some [.mailbox (bytes "=?us-ascii?Q?id?=@d")] :=
  ⟨observed (by decide +kernel), observed (by decide +kernel), rfl⟩

theorem forbidden_fields :
    ["Received", "Message-ID", "References", "Content-Disposition", "Content-Type", "To"].all
      (fun name => !Display.eligibleText (field name "=?utf-8?Q?lookalike?=")) := by decide +kernel


/-- Each character in these literals is one checked ctext leaf. Only an
actual Folding node introduces linear whitespace. -/
def ctext (s : String) (rest : Wire.CommentBody := .end_ none)
    (before : Option Wire.Folding := none) : Wire.CommentBody :=
  match bytes s with
  | [] => rest
  | b :: bs => .char before (.plain [b]) (bs.foldr (fun c => .char none (.plain [c])) rest)

def sp : Wire.Folding := ⟨[32], []⟩
def foldTab : Wire.Folding := ⟨[], [[9]]⟩
def nestedComment := ctext "note" (.nested (some sp)
  (ctext "=?ISO-8859-1?Q?a?=" (ctext "=?ISO-8859-1?Q?b?=" (.end_ none) (some foldTab)))
  (.char (some sp) (.escaped [61]) (ctext "?US-ASCII?Q?trap?=")))

def quoted : Wire.WordCore := .quoted
  ⟨(bytes "=?US-ASCII?Q?literal?=").map (fun b => (none, .plain [b])), none⟩

def foldedName : Wire.DisplayName :=
  ⟨⟨none, .atom (atom "=?US-ASCII?Q?Keith?="), some (.fws sp)⟩,
   [.word ⟨some (.fws foldTab), .atom (atom "=?US-ASCII?Q?_Moore?="), none⟩,
    .word ⟨some (.fws sp), quoted, some (.comments (some sp, nestedComment) [] (some sp))⟩]⟩

def foldedForm := Wire.AddressForm.mailboxList ⟨[], .named (some foldedName)
  ⟨none, ⟨none, ⟨.dotAtom (label "=?us-ascii?Q?id?="), .dotAtom (label "d")⟩⟩, none⟩, []⟩

def foldedSource := "=?US-ASCII?Q?Keith?= \r\n\t=?US-ASCII?Q?_Moore?= \"=?US-ASCII?Q?literal?=\" " ++
  "(note (=?ISO-8859-1?Q?a?=\r\n\t=?ISO-8859-1?Q?b?=) \\=?US-ASCII?Q?trap?=) <=?us-ascii?Q?id?=@d>"
def foldedField : Message.Header := ⟨field "From" foldedSource, fromField.witness⟩
def foldedReading : Message.Reading := ⟨.current [] [oldDateField, foldedField], none⟩
def foldedWire := bytes ("Date: Fri, 21 Nov 1997 09:55:06 -0600\r\nFrom:" ++ foldedSource ++ "\r\n")

theorem folded_meaning : foldedForm.meaning .ascii = Message.AddressReading.mailboxList
    (bytes "=?us-ascii?Q?id?=@d") [] := by decide +kernel

theorem folded_reads : Reads {} foldedWire (.plain foldedReading) := by
  refine .plain ⟨by decide +kernel, (by change Wire.framed .ascii .modern _; decide +kernel),
    ⟨rfl, by decide, by decide +kernel⟩, ?_⟩ ?_ (by decide)
  · intro h mem
    simp [foldedReading, Message.Layout.headers] at mem
    rcases mem with rfl | rfl
    · exact ⟨by decide, ⟨rfl, by decide⟩, rfl, rfl, Wire.simple_date (by decide +kernel) _⟩
    · exact ⟨by decide, ⟨rfl, by decide⟩, rfl, Or.inr (by decide +kernel), foldedForm,
        by decide +kernel, by decide +kernel, folded_meaning⟩
  · intro h mem
    simp [foldedReading, Message.Layout.headers] at mem
    rcases mem with rfl | rfl <;> decide +kernel

/-- §6.2 elides FWS between the two phrase words and inside the nested
comment. The quoted string, escaped equals and addr-spec retain their spelling. -/
theorem folded_display :
    Display.At {} foldedWire (.plain foldedReading) foldedField
      [.text "Keith", .text " Moore", .source [32], .source (bytes "\"=?US-ASCII?Q?literal?=\""),
       .source [32], .source [40], .source (bytes "note"), .source [32], .source [40],
       .text "a", .text "b", .source [41], .source [32], .source (bytes "\\="),
       .source (bytes "?US-ASCII?Q?trap?="), .source [41], .source [32]] ∧
    foldedField.addresses? = some [.mailbox (bytes "=?us-ascii?Q?id?=@d")] := by
  exact ⟨.address foldedForm folded_reads (by simp [Interpretation.message, foldedReading, Message.Layout.headers])
    (by decide +kernel) (by decide +kernel) folded_meaning (by decide +kernel), rfl⟩

/-- A permitted partition of an atom or of a comment's ctext cannot expose
a suffix as a word. An escaped SP is a quoted-pair, so §6.2 retains it. -/
theorem protected_fragments :
    let a := "=?US-ASCII?Q?a?="
    let split : Wire.DisplayName := ⟨⟨none, .atom (atom "x"), none⟩, [.word ⟨none, .atom (atom a), none⟩]⟩
    (split.piece .ascii).valid .modern ∧ Display.nameRuns .ascii split = [[.source (bytes ("x" ++ a))]] ∧
    Display.commentDisplay (ctext "x" (ctext a)) = [.source (bytes ("x" ++ a))] ∧
    Display.commentDisplay (ctext a (.char none (.escaped [32]) (ctext a))) =
      [.text "a", .source [92, 32], .text "a"] := by decide +kernel

theorem protected_content :
    (Display.formRuns .ascii foldedForm).all (fun run =>
      [EncodedWord.Display.text "id", .text "literal", .text "trap"].all (!run.contains ·)) := by
  decide +kernel

/-- Obsolete phrase witnesses next to one another are joined before display.
The angle-bracketed ID interrupts the run and contributes no candidate bytes. -/
theorem reply_boundaries :
    let phrase := fun s => ReplyItem.phrase (.words ⟨bytes s, bytes s⟩ [])
    let id := MsgId.mk none (.dotAtom (bytes "=?US-ASCII?Q?id?=")) (.dotAtom [100]) none
    Display.replyPhrases [phrase "x", phrase "=?US-ASCII?Q?a?=", .id id, phrase "b"] =
      [bytes "x=?US-ASCII?Q?a?=", bytes "b"] := by decide +kernel

private theorem no_placement {q src v ds} (raw : Message.RawField) (w : raw.tag.rule.Witness)
    (ineligible : Display.eligibleText raw = false) (kind : raw.tag.rule = .text ∨ raw.tag.rule = .received) :
    ¬ Display.At q src v ⟨raw, w⟩ ds := by
  have blocked {r : Message.Rule} (x : r.Witness) (hr : r = .text ∨ r = .received) :
      (∀ e f, ¬ Display.sameAddress e f r x) ∧ (∀ s, ¬ Display.phraseSpan r x s) ∧ Display.outerClaims r x = [] := by
    rcases hr with rfl | rfl <;> exact ⟨fun _ _ h => h, fun _ h => h, rfl⟩
  obtain ⟨addr, phrase, claims⟩ := blocked w kind
  intro d
  cases d with
  | text _ _ ht => simp [Display.headerText?, ineligible] at ht
  | address f _ _ _ _ same _ => exact addr _ f same
  | keyword _ _ _ _ mem _ => exact phrase _ mem
  | comment _ _ _ _ mem _ => simp only [claims, List.not_mem_nil] at mem

/-- Independent of which reading or display is proposed for these bytes. -/
theorem protected_headers {q src v ds} :
    (∀ w, ¬ Display.At q src v ⟨field "Received" "(=?US-ASCII?Q?trace?=); Fri, 21 Nov 1997 09:55:06 -0600", w⟩ ds) ∧
    (∀ w, ¬ Display.At q src v ⟨field "Content-Type" "text/plain; name=\"=?US-ASCII?Q?file?=\"", w⟩ ds) ∧
    (∀ w, ¬ Display.At q src v ⟨field "Content-Disposition" "attachment; filename=\"=?US-ASCII?Q?file?=\"", w⟩ ds) :=
  ⟨fun w => no_placement _ w (by decide) (Or.inr rfl),
   fun w => no_placement _ w (by decide) (Or.inl rfl),
   fun w => no_placement _ w (by decide) (Or.inl rfl)⟩

end Silmaril.Formats.Email.Eml.DisplayExamples
