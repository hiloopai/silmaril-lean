module

public import Silmaril.Formats.Email.Eml.Defs
public import Silmaril.Formats.Email.Mime.EncodedWord.Thms

/-! # RFC 2047 display observations from parsed field syntax -/

@[expose] public section

namespace Silmaril.Formats.Email.Eml.Display

open IMF IMF.FieldValues Mime
open EncodedWord (Context Side displayRun receive)

def pairs : List Octets → List (Octets × Octets)
  | gap :: token :: rest => (gap, token) :: pairs rest
  | [gap] => [(gap, [])]
  | [] => []

/-- Runs alternate between whole words and whole gaps. An empty exterior
token retains leading/trailing whitespace through the same display rule. -/
def run (ctx : Context) (edge : Side) (s : Octets) : List EncodedWord.Display :=
  let chunks := (unfoldField s).splitBy (fun a b => wsp a == wsp b)
  match chunks with
  | [] => []
  | first :: rest =>
    if first.head?.any wsp then displayRun ctx edge edge [] (pairs chunks)
    else displayRun ctx edge edge first (pairs rest)

def eligibleText (f : Message.RawField) : Bool :=
  let name := f.name.map lowerAscii
  f.tag == .subject || f.tag == .comments || name == "content-description".toUTF8.data.toList ||
    "x-".toUTF8.data.toList.isPrefixOf name

def headerText? (h : Message.Header) : Option (List EncodedWord.Display) :=
  if eligibleText h.raw then some (run .unstructured .fieldEdge h.raw.body) else none

/-- A flat comment comprised of actual ctext and folding whitespace. A
quoted-pair cannot synthesize a candidate delimiter. -/
def commentText? : Wire.CommentBody → Option Octets
  | .end_ ws => some ((Wire.Piece.optional Wire.Folding.piece ws).source)
  | .char ws (.plain c) rest => do
    return (Wire.Piece.optional Wire.Folding.piece ws).source ++ c ++ (← commentText? rest)
  | _ => none

def commentRuns (ws : Option Wire.CFWS) : List (List EncodedWord.Display) :=
  match ws with
  | some (.comments first more _) =>
    (first :: more).filterMap fun (_, c) => (commentText? c).map (run .comment .commentSyntax)
  | _ => []

def phraseWord (e : Wire.Encoding) (left right : Side) (w : Wire.Word) : List (List EncodedWord.Display) :=
  let core := match w.core with
    | .atom a =>
      let src := (a.piece e).source
      [(receive ⟨.phrase, left, right⟩ src).display src]
    | .quoted _ => []
  commentRuns w.before ++ [core] ++ commentRuns w.after

/-- Two adjacent atom pieces with no intervening CFWS are one lexical run.
A derivation that partitions that run cannot create an encoded-word edge. -/
def atomEdge : Option Wire.NameToken → Option Wire.NameToken → Side
  | some (.word ⟨_, .atom _, none⟩), some (.word ⟨none, .atom _, _⟩) => .joined
  | _, _ => .phraseToken

def tokenRuns (e : Wire.Encoding) (prev : Option Wire.NameToken) :
    List Wire.NameToken → List (List EncodedWord.Display)
  | [] => []
  | t :: ts =>
    let runs := match t with
      | .word w => phraseWord e (atomEdge prev (some t)) (atomEdge (some t) ts.head?) w
      | .space ws => commentRuns (some ws)
      | .period => []
    runs ++ tokenRuns e (some t) ts

def nameRuns (e : Wire.Encoding) (d : Wire.DisplayName) : List (List EncodedWord.Display) :=
  tokenRuns e none (.word d.first :: d.rest)

def mailboxRuns (e : Wire.Encoding) : Wire.Mailbox → List (List EncodedWord.Display)
  | .bare _ => []
  | .named d angle => d.toList.flatMap (nameRuns e) ++ commentRuns angle.before ++ commentRuns angle.after

def addressRuns (e : Wire.Encoding) : Wire.Address → List (List EncodedWord.Display)
  | .mailbox m => mailboxRuns e m
  | .group name members after =>
    nameRuns e name ++ (members.toList.flatMap Wire.GroupList.mailboxes).flatMap (mailboxRuns e) ++
      commentRuns after

def formRuns (e : Wire.Encoding) : Wire.AddressForm → List (List EncodedWord.Display)
  | .mailbox m => mailboxRuns e m
  | .mailboxList xs => (xs.first :: xs.tailValues).flatMap (mailboxRuns e)
  | .address a => addressRuns e a
  | .addressList xs => (xs.first :: xs.tailValues).flatMap (addressRuns e)

/-- Tie a concrete address derivation, including its choice of outer
production, to the dependent field witness. -/
def sameAddress (e : Wire.Encoding) (f : Wire.AddressForm) :
    (r : Message.Rule) → r.Witness → Prop
  | .from_, a | .sender, a | .destinations, a => f.meaning e = a
  | .blind, .addresses a more => f.meaning e = .addressList a more
  | _, _ => False

def keywordSpan : (r : Message.Rule) → r.Witness → Octets → Prop
  | .keywords, k, span => span ∈ k.phraseBytes
  | _, _, _ => False

/-- Display in a particular header occurrence of the whole reading. The
unstructured branch uses a field allowlist. The structured branch can only
visit a display phrase or its outer comments in a checked address tree. -/
inductive At (q : Eml.Profile) (wire : Octets) (v : Interpretation) :
    Message.Header → List EncodedWord.Display → Prop where
  | text {h ds} : Reads q wire v → h ∈ v.message.layout.headers →
      headerText? h = some ds → At q wire v h ds
  | address {h ds} (form : Wire.AddressForm) : Reads q wire v → h ∈ v.message.layout.headers →
      (form.piece q.alphabet).valid q.production → (form.piece q.alphabet).source = h.raw.body →
      sameAddress q.alphabet form h.raw.tag.rule h.witness →
      ds ∈ formRuns q.alphabet form → At q wire v h ds
  | keyword {h ds} (name : Wire.DisplayName) : Reads q wire v → h ∈ v.message.layout.headers →
      (name.piece q.alphabet).valid q.production →
      keywordSpan h.raw.tag.rule h.witness (name.piece q.alphabet).source →
      ds ∈ nameRuns q.alphabet name → At q wire v h ds

end Silmaril.Formats.Email.Eml.Display
