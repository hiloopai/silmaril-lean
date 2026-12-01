module

public import Silmaril.Formats.Email.IMF.Message.Thms
public import Silmaril.Formats.Email.IMF.FieldValues.Examples

/-! # Whole-wire examples with finite, single-line framing and address fixtures -/

@[expose] public section

namespace Silmaril.Formats.Email.IMF.Message.Examples

open FieldValues
open FieldValues.Examples (bytes friday lexicon)

def raw (name value : String) (padding : String := "") : RawField :=
  ⟨bytes name, bytes padding, bytes value⟩

def line (s : Octets) : Bool :=
  s.length ≤ 998 && s.all (fun b => 0 < b && b < 128 && b != 13 && b != 10)

def mailboxA := bytes "a@d"
def mailboxB := bytes "b@d"
def team := Address.group (bytes "Team") [mailboxA, mailboxB]
def robot := Address.group (bytes "Robot") []

def addressTable : List (Octets × AddressReading) := [
  (mailboxA, .mailboxList mailboxA []), (mailboxA, .addressList (.mailbox mailboxA) []),
  (mailboxB, .mailbox mailboxB), (mailboxB, .addressList (.mailbox mailboxB) []),
  (bytes "Team:a@d,b@d;", .addressList team []), (bytes "Team:a@d,b@d;", .address team),
  (bytes "Robot:;", .addressList robot []), (bytes "Robot:;", .address robot)]

/-- A single independently supplied decomposition. Even the fixture checks
the physical length and ASCII alphabet of every single-line field and body. -/
def fixture (expected : Frame) : Grammar where
  framed _ f := f = expected ∧
    f.fields.all (fun a => line (a.name ++ a.beforeColon ++ [58] ++ a.body)) ∧ f.body.all line
  lexicon := lexicon
  address _ s a := (s, a) ∈ addressTable

private instance (p : Profile) (k : Terminal) (s v : Octets) :
    Decidable (lexicon.reads p k s v) := by
  cases k <;> unfold Lexicon.reads lexicon <;> dsimp <;> infer_instance

private instance (p : Profile) (s : Surface) (src : Octets) :
    Decidable (SurfaceOn lexicon p src s) := by
  unfold SurfaceOn Surface.Valid
  infer_instance

private instance (f : Frame) (p : Profile) (src : Octets) (k : Rule) (w : k.Witness) :
    Decidable (k.Matches (fixture f) p src w) := by
  cases k <;> dsimp only [Rule.Matches, fixture] <;> try infer_instance
  cases w <;> dsimp only [Rule.Matches, fixture] <;> infer_instance

private instance (f : Frame) (p : Profile) (e : Edition) (form : Form) (h : Header) :
    Decidable (h.Valid (fixture f) p e form) := by
  unfold Header.Valid
  cases form <;> dsimp only <;> infer_instance

private instance (l : Layout) (p : Profile) : Decidable (l.Valid p) := by
  cases l <;> unfold Layout.Valid <;> infer_instance

private instance (f : Frame) (p : Profile) (e : Edition) (wire : Octets) (r : Reading) :
    Decidable (Reads (fixture f) p e wire r) := by
  unfold Reads
  change Decidable (_ ∧ (_ = f ∧ _ = true ∧ _ = true) ∧ r.layout.Valid p ∧ _)
  infer_instance

def date := " Fri, 21 Nov 1997 09:55:06 -0600"
def dateField : Header := ⟨raw "Date" date, friday⟩
def fromField : Header := ⟨raw "From" "a@d", AddressReading.mailboxList mailboxA []⟩
def path : Header := ⟨raw "Return-Path" "<>", Path.empty none none none⟩
def stamp : Header := ⟨raw "Received" (";" ++ date), Received.stamped (.empty none) friday⟩
def extra : Header := ⟨raw "X-Hop" "", Unstructured.modern [] []⟩
def resentDate : Header := ⟨raw "Resent-Date" date, friday⟩
def resentFrom : Header := ⟨raw "Resent-From" "a@d", AddressReading.mailboxList mailboxA []⟩
def resentBlind : Header := ⟨raw "Resent-Bcc" "(c)", Blind.blank (some (bytes "(c)"))⟩
def blind : Header := ⟨raw "bCc" "", Blind.blank none⟩
def subject : Header := ⟨raw "Subject" "", Unstructured.modern [] []⟩

def forwarded : Reading :=
  ⟨.current [.trace (some path) stamp [] [extra], .resent [resentFrom, resentBlind, resentDate]]
    [fromField, blind, dateField], some (bytes "hello")⟩

def forwardedWire := bytes ("Return-Path:<>\r\nReceived:;" ++ date ++
  "\r\nX-Hop:\r\nResent-From:a@d\r\nResent-Bcc:(c)\r\nResent-Date:" ++ date ++
  "\r\nFrom:a@d\r\nbCc:\r\nDate:" ++ date ++ "\r\n\r\nhello")

theorem trace_resent_and_empty_bcc :
    Reads (fixture forwarded.frame) .modern .rfc5322 forwardedWire forwarded := by decide

theorem forwarded_on_receipt :
    Reads (fixture forwarded.frame) .receive .rfc6854 forwardedWire forwarded :=
  reads_6854 (reads_receive (fun _ h => h) (fun _ _ h => h) trace_resent_and_empty_bcc)

theorem visible_empty_bcc :
    forwarded.destinationOccurrences .bcc = [[]] ∧ forwarded.destinationOccurrences .cc = [] := by decide

theorem absent_and_empty_body :
    (Frame.mk [blind.raw] none).wire = bytes "bCc:\r\n" ∧
    (Frame.mk [blind.raw] (some [])).wire = bytes "bCc:\r\n\r\n" := by decide

def duplicate : Reading := ⟨.obsolete [dateField, subject, fromField, subject], none⟩

theorem duplicate_on_receipt :
    Reads (fixture duplicate.frame) .receive .rfc5322 duplicate.frame.wire duplicate := by decide

theorem duplicate_rejected (e : Edition) : ¬ Accepts (fixture duplicate.frame) .modern e duplicate.frame.wire := by
  rintro ⟨r, hr⟩
  have hc := modern_regular_count hr (t := .subject) rfl rfl
  rw [hr.2.1.1] at hc
  exact (by decide : ¬ (duplicate.frame.fields.map RawField.tag).count .subject ≤ 1) hc

def badId := raw "mEsSaGe-Id" "<a.d>"
def badFrame : Frame := ⟨[dateField.raw, fromField.raw, badId], none⟩

theorem malformed_reserved_rejected (p : Profile) (e : Edition) :
    ¬ Accepts (fixture badFrame) p e badFrame.wire := by
  rintro ⟨r, hr⟩
  have hm : badId ∈ r.frame.fields := by rw [hr.2.1.1]; decide
  obtain ⟨w, ok⟩ := header_of_reads hr hm
  apply (by decide : (64 : UInt8) ∉ badId.body)
  exact msg_id_at (L := lexicon) (p := p) ⟨w, ok.2.2.2⟩

def oldReply : Header := ⟨raw "Resent-Reply-To" "a@d" "\t", AddressReading.addressList (.mailbox mailboxA) []⟩
def oldBlind : Header := ⟨raw "Bcc" "(c),," " ", Blind.obsolete [some (bytes "(c)"), none] none⟩
def oldStamp : Header := ⟨raw "Received" "" "\t", Received.obsolete (.empty none)⟩
def toA : Header := ⟨raw "To" "a@d", AddressReading.addressList (.mailbox mailboxA) []⟩
def toB : Header := ⟨raw "TO" "b@d", AddressReading.addressList (.mailbox mailboxB) []⟩

def old : Reading := ⟨.obsolete [toB, oldReply, oldBlind, toA, oldStamp], none⟩
def oldWire := bytes "TO:b@d\r\nResent-Reply-To\t:a@d\r\nBcc :(c),,\r\nTo:a@d\r\nReceived\t:\r\n"

theorem obsolete_whole_message : Reads (fixture old.frame) .receive .rfc5322 oldWire old := by decide

theorem obsolete_excludes_generation (e : Edition) : ¬ Accepts (fixture old.frame) .modern e oldWire := by
  rintro ⟨r, hr⟩
  have hn := (modern_required hr).1
  rw [hr.2.1.1] at hn
  contradiction

theorem obsolete_destination_order :
    (old.destinationOccurrences .to).flatten = [.mailbox mailboxB, .mailbox mailboxA] := by decide

def groupFrom : Header := ⟨raw "From" "Team:a@d,b@d;", AddressReading.addressList team []⟩
def groupSender : Header := ⟨raw "Sender" "Team:a@d,b@d;", AddressReading.address team⟩
def robotFrom : Header := ⟨raw "From" "Robot:;", AddressReading.addressList robot []⟩
def singleSender : Header := ⟨raw "Sender" "b@d", AddressReading.mailbox mailboxB⟩

def regular (xs : List Header) : Reading := ⟨.current [] xs, none⟩

theorem updated_originators :
    let r := regular [dateField, groupFrom, singleSender]
    Reads (fixture r.frame) .modern .rfc6854 r.frame.wire r ∧ groupFrom.usesOriginatorGroup := by decide

theorem empty_group_originator :
    let r := regular [dateField, robotFrom]
    Reads (fixture r.frame) .modern .rfc6854 r.frame.wire r := by decide

theorem sender_rules :
    ¬ Rule.from_.allows .rfc5322 .current (.addressList team []) ∧
    ¬ (regular [dateField, groupFrom]).layout.Valid .modern ∧
    ¬ (regular [dateField, groupFrom, groupSender]).layout.Valid .modern := by decide

theorem block_boundaries :
    (Block.resent [resentDate, resentFrom]).valid ∧
    ¬ (Block.resent [resentDate, resentFrom, resentDate]).valid ∧
    ¬ (Block.resent [resentFrom]).valid ∧
    ¬ (Block.trace (some path) extra [] []).valid := by decide

theorem extension_and_delimiters :
    (raw "X-!" "").tag = .extension ∧ (raw "X-!" "").validName ∧
    ¬ (raw "" "").validName ∧ ¬ (raw "X:Y" "").validName ∧ ¬ (raw "X Y" "").validName ∧
    (raw "rEsEnt-RePlY-tO" "").tag = .resentReplyTo := by decide

theorem blank_destinations (name : String) (p : Profile)
    (tag : (raw name "").tag.rule = .destinations) (e : Edition) (f : Form) :
    ¬ ∃ w, (Header.mk (raw name "") w).Valid (fixture old.frame) p e f := by
  rintro ⟨w, hw⟩
  have hm := hw.2.2.2
  change Rule.Matches _ p [] (raw name "").tag.rule w at hm
  clear hw
  generalize he : (raw name "").tag.rule = rule at w hm
  rw [tag] at he
  subst rule
  have noEmpty : [] ∉ addressTable.map Prod.fst := by decide
  exact noEmpty (List.mem_map.mpr ⟨([], w), hm, rfl⟩)

theorem stamped_precolon_excluded :
    let h : Header := ⟨raw "Received" (";" ++ date) " ", Received.stamped (.empty none) friday⟩
    ¬ h.Valid (fixture old.frame) .receive .rfc5322 .current ∧
    ¬ h.Valid (fixture old.frame) .receive .rfc5322 .obsolete := by decide

def resentGroup : Header := ⟨raw "Resent-From" "Team:a@d,b@d;", AddressReading.addressList team []⟩
def resentAgent : Header := ⟨raw "Resent-Sender" "Robot:;", AddressReading.address robot⟩

theorem updated_resent :
    let r : Reading := ⟨.current [.resent [resentGroup, resentAgent, resentDate]] [dateField, fromField], none⟩
    Reads (fixture r.frame) .modern .rfc6854 r.frame.wire r ∧
    ¬ (Block.resent [resentGroup, resentDate]).valid := by decide

theorem simple_wire :
    let r := simple (bytes date) mailboxA mailboxA friday (some [])
    Reads (fixture r.frame) .modern .rfc5322
      (bytes ("Date:" ++ date ++ "\r\nFrom:a@d\r\n\r\n")) r := by decide

end Silmaril.Formats.Email.IMF.Message.Examples
