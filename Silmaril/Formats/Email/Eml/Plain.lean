module

public import Silmaril.Formats.Email.Eml.Defs

/-! # Deterministic modern ASCII text subset with whole-field certificates -/

@[expose] public section

namespace Silmaril.Formats.Email.Eml.Plain

open IMF IMF.FieldValues IMF.Message

def numeral? (min : Nat) (max : Option Nat) (s : Octets) : Option (Numeral min max) := do
  let ds ← s.mapM fun b => do
    guard (48 ≤ b)
    let n := b.toNat - 48
    if h : n < 10 then some (Fin.mk n h) else none
  if h : min ≤ ds.length ∧ max.all (ds.length ≤ ·) then return ⟨ds, h.1, h.2⟩ else none

def spelling? (name : String) (s : Octets) : Option (NameSpelling name) :=
  if h : s.map lowerAscii = name.toUTF8.data.toList.map lowerAscii then some ⟨s, h⟩ else none

def month? (s : Octets) : Option MonthToken :=
  (List.finRange 12).findSome? fun i => do
    return ⟨i, ← spelling? (InternetDate.Internal.monthName (i.val + 1)) s⟩

def weekday? (s : Octets) : Option WeekdayToken := do
  guard (s.getLast? == some 44)
  [Std.Time.Weekday.monday, .tuesday, .wednesday, .thursday, .friday, .saturday, .sunday].findSome?
    fun d => do return ⟨d, ← spelling? (InternetDate.Internal.shortWeekdayName d) s.dropLast,
      .modern (some [32]) ()⟩

def clock? (s : Octets) : Option ClockToken := do
  return ⟨← numeral? 2 (some 2) s, .modern () ()⟩

/-- Date: [ SP weekday "," ] SP day SP month SP year SP hh:mm:ss SP ±hhmm.
All digit values and name spellings come from this field. -/
def date? (s : Octets) : Option FieldValues.DateTime := do
  let [] :: words := s.splitOn 32 | none
  let (wd, words) ← match words with
    | w :: tail =>
      if w.getLast? == some 44 then (weekday? w).map fun d => (some d, tail)
      else some (none, words)
    | [] => none
  let [dd, mm, yy, time, zone] := words | none
  let [hour, minute, second] := time.splitOn 58 | none
  let sign :: digits := zone | none
  guard (sign == 43 || sign == 45)
  return {
    weekday := wd
    day := ⟨← numeral? 1 (some 2) dd, .modern (some [32]) [32]⟩
    month := ← month? mm
    year := .modern [32] (← numeral? 4 none yy) [32]
    hour := ← clock? hour
    minute := ← clock? minute
    second := some (← clock? second)
    zone := .numeric [32] (sign == 45) (← numeral? 2 (some 2) (digits.take 2))
      (← numeral? 2 (some 2) (digits.drop 2))
    trailing := none }

def dotted? (s : Octets) : Option (Wire.Dotted Octets) := do
  let x :: xs := s.splitOn 46 | none
  return ⟨x, xs⟩

def mailbox? (s : Octets) : Option Wire.Mailbox := do
  let pad := s.takeWhile wsp
  let [localBytes, domain] := (s.drop pad.length).splitOn 64 | none
  let localDot := Wire.simpleDotAtom (← dotted? localBytes)
  let before := if pad.isEmpty then none else some (Wire.CFWS.fws ⟨pad, []⟩)
  return .bare ⟨.dotAtom { localDot with before }, .dotAtom (Wire.simpleDotAtom (← dotted? domain))⟩

def unstructured? (s : Octets) : Option Unstructured := do
  let mut text : List (Option Octets × Visible) := []
  let mut space : List Wsp := []
  for b in s do
    if h : wsp b then space := ⟨b, h⟩ :: space
    else if h : vchar b then
      let ws := if space.isEmpty then none else some (space.reverse.map Subtype.val)
      text := (ws, ⟨b, h⟩) :: text
      space := []
    else return ← none
  return .modern text.reverse space.reverse

abbrev Match (r : Rule) (s : Octets) :=
  {w : r.Witness // r.Matches Wire.grammar .modern s w}

def address? (s : Octets) (form : Wire.AddressForm) :
    Option {a : AddressReading // Wire.address .ascii .modern s a} :=
  let piece := form.piece .ascii
  if h : (Wire.splitLines s).all (List.all · Wire.headerChar) ∧ piece.valid .modern ∧ piece.source = s then
    some ⟨form.meaning .ascii, Or.inr h.1, form, h.2.1, h.2.2, rfl⟩
  else none

def value? (s : Octets) : (r : Rule) → Option (Match r s)
  | .date => do
    let d ← date? s
    if h : d.surface.bytes = s ∧ Wire.simpleDate d then
      return ⟨d, h.1, Wire.simple_date h.2 _⟩ else none
  | .from_ => do
    let m ← mailbox? s
    address? s (.mailboxList ⟨[], m, []⟩)
  | .sender => do address? s (.mailbox (← mailbox? s))
  | .destinations => do
    let m ← mailbox? s
    address? s (.addressList ⟨[], .mailbox m, []⟩)
  | .blind => if h : s = [] then some ⟨.blank none, h.symm, Or.inl rfl, nofun⟩ else none
  | .text => do
    let t ← unstructured? s
    if h : t.surface.bytes = s ∧ t.surface.obsolete = false ∧ t.surface.claims.all Wire.simpleClaim then
      return ⟨t, h.1, Or.inl h.2.1, fun c hc => Wire.simple_claim (List.all_eq_true.mp h.2.2 c hc)⟩
    else none
  | _ => none

abbrev CheckedHeader := {h : Header // h.Valid Wire.grammar .modern .rfc5322 .current ∧ h.interpret?.isSome}

def checkedHeader? (raw : RawField) : Option CheckedHeader := do
  let ⟨w, matched⟩ ← value? raw.body raw.tag.rule
  let h := Header.mk raw w
  if ok : raw.validName ∧ raw.beforeColon = [] ∧ raw.tag ≠ .resentReplyTo ∧
      raw.tag.rule.allows .rfc5322 .current w ∧ h.interpret?.isSome then
    return ⟨h, ⟨ok.1, ⟨ok.2.1, ok.2.2.1⟩, ok.2.2.2.1, matched⟩, ok.2.2.2.2⟩
  else none

def header? (raw : RawField) : Option CheckedHeader := do
  guard ([Tag.date, .from_, .sender, .to, .cc, .replyTo, .bcc, .subject].contains raw.tag)
  checkedHeader? raw

/-- Sound by construction. A successful frame supplies the exact byte equality.
Every elaborated witness must reproduce its raw field in order. -/
def checked? (src : Octets) : Option {r : Reading // Reads ({} : Eml.Profile) src (.plain r)} :=
  match hframe : Wire.frame? .ascii .modern src with
  | none => none
  | some f => do
    let checked ← f.fields.mapM header?
    let hs := checked.map Subtype.val
    let r : Reading := ⟨.current [] hs, f.body⟩
    if ok : r.frame = f ∧ hs.all (·.tag.regular) ∧ cardinality hs .date .from_ .sender ∧
        f.fields.any isMimeField = false then
      let exactFrame := Wire.frame_iff.mp hframe
      have allChecked (h : Header) (mem : h ∈ r.layout.headers) :
          h.Valid Wire.grammar .modern .rfc5322 .current ∧ h.interpret?.isSome := by
        obtain ⟨c, _, rfl⟩ := List.mem_map.mp (show h ∈ checked.map Subtype.val from mem)
        exact c.property
      return ⟨r, .plain ⟨ok.1 ▸ exactFrame.1, ok.1 ▸ exactFrame.2,
        ⟨rfl, ok.2.1, ok.2.2.1⟩, fun h hm => (allChecked h hm).1⟩
        (fun h hm => (allChecked h hm).2) (ok.1 ▸ ok.2.2.2)⟩
    else none

def parse? (b : ByteArray) : Option Reading := (checked? b.data.toList).map Subtype.val

end Silmaril.Formats.Email.Eml.Plain
