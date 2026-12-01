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

end Silmaril.Formats.Email.Eml.DisplayExamples
