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

/-- Fragments from a checked production. Only real FWS can separate two
candidates for §6.2 elision. Quoted-pairs, delimiters and quoted strings
carry literal display observations. -/
inductive Span where
  | token (source : Octets)
  | gap (unfolded : Octets)
  | syntax_ (shown : List EncodedWord.Display)

def coalesce : Span → List Span → List Span
  | .token a, .token b :: rest => .token (a ++ b) :: rest
  | .gap a, .gap b :: rest => .gap (a ++ b) :: rest
  | a, rest => a :: rest

def Span.result (ctx : Context) (edge : Side) : Span → EncodedWord.Result
  | .token src => receive ⟨ctx, edge, edge⟩ src
  | _ => .ordinary

/-- Spans are coalesced before recognition. An atom or ctext derivation
cannot create a new word boundary by splitting contiguous characters. -/
def render (ctx : Context) (edge : Side) (spans : List Span) : List EncodedWord.Display :=
  go .ordinary (spans.foldr coalesce [])
where
  go (prev : EncodedWord.Result) : List Span → List EncodedWord.Display
    | [] => []
    | .gap ws :: rest =>
      let next := rest.head?.map (Span.result ctx edge) |>.getD .ordinary
      let kept := EncodedWord.displayGap prev ws next
      (if kept.isEmpty then [] else [.source kept]) ++ go .ordinary rest
    | (t@(.token src)) :: rest =>
      let word := t.result ctx edge
      word.display src :: go word rest
    | .syntax_ shown :: rest => shown ++ go .ordinary rest

def gaps (f : Option Wire.Folding) : List Span := f.toList.map fun w => .gap w.piece.value

/-- Nested parentheses and quoted-pairs are retained in their literal spelling.
Recognition runs independently inside each pair of actual comment delimiters. -/
def commentSpans : Wire.CommentBody → List Span
  | .end_ ws => gaps ws
  | .char ws c rest =>
    let t := match c with
      | .plain s => Span.token s
      | .escaped s => Span.syntax_ [.source (92 :: s)]
    gaps ws ++ t :: commentSpans rest
  | .nested ws inside rest =>
    let body := render .comment .commentSyntax (commentSpans inside)
    gaps ws ++ .syntax_ ([.source [40]] ++ body ++ [.source [41]]) :: commentSpans rest

def commentDisplay (body : Wire.CommentBody) : List EncodedWord.Display :=
  render .comment .commentSyntax (commentSpans body)

def commentRuns : Option Wire.CFWS → List (List EncodedWord.Display)
  | some (.comments first more _) => (first :: more).map fun (_, c) => commentDisplay c
  | _ => []

def cfwsSpans : Wire.CFWS → List Span
  | .fws ws => gaps (some ws)
  | .comments first more ws =>
    (first :: more).flatMap (fun (before, c) =>
      gaps before ++ [.syntax_ ([.source [40]] ++ commentDisplay c ++ [.source [41]])]) ++ gaps ws

def nameSpans (e : Wire.Encoding) : Wire.NameToken → List Span
  | .space ws => cfwsSpans ws
  | .period => [.syntax_ [.source [46]]]
  | .word w =>
    let core := match w.core with
      | .atom a => Span.token (a.piece e).source
      | .quoted _ => Span.syntax_ [.source (unfoldField (w.core.piece e).source)]
    w.before.toList.flatMap cfwsSpans ++ core :: w.after.toList.flatMap cfwsSpans

/-- Complete observation of a supplied display-name witness, including
intervening literal syntax and unfolded exterior whitespace. -/
def nameDisplay (e : Wire.Encoding) (d : Wire.DisplayName) : List EncodedWord.Display :=
  render .phrase .phraseToken ((Wire.NameToken.word d.first :: d.rest).flatMap (nameSpans e))

/-- The complete display phrase, maximal atom/FWS runs between specials, and
individual comment interiors. A comment or quoted string interrupts §6.2
adjacency and remains observable in the complete phrase. -/
def nameRuns (e : Wire.Encoding) (d : Wire.DisplayName) : List (List EncodedWord.Display) :=
  let ts := Wire.NameToken.word d.first :: d.rest
  let spans := ts.flatMap (nameSpans e)
  let showRun := render .phrase .phraseToken
  let groups := spans.splitOnP fun | .syntax_ _ => true | _ => false
  let comments := ts.flatMap fun
    | .space ws => commentRuns (some ws)
    | .word w => commentRuns w.before ++ commentRuns w.after
    | .period => []
  nameDisplay e d :: (if groups.length ≤ 1 then [] else
    (groups.filter (·.any fun | .token .. => true | _ => false)).map showRun) ++ comments

def mailboxRuns (e : Wire.Encoding) : Wire.Mailbox → List (List EncodedWord.Display)
  | .bare _ => []
  | .named d angle => d.toList.flatMap (nameRuns e) ++ commentRuns angle.before ++ commentRuns angle.after

def seriesRuns {α} (visit : α → List (List EncodedWord.Display)) (xs : Wire.AddressSeries α) :=
  xs.leading.flatMap commentRuns ++ visit xs.first ++ xs.rest.flatMap fun
    | .item x => visit x
    | .empty ws => commentRuns ws

def groupRuns (e : Wire.Encoding) : Wire.GroupList → List (List EncodedWord.Display)
  | .members xs => seriesRuns (mailboxRuns e) xs
  | .space ws => commentRuns (some ws)
  | .emptySlots first rest trailing => (first :: rest ++ [trailing]).flatMap commentRuns

def addressRuns (e : Wire.Encoding) : Wire.Address → List (List EncodedWord.Display)
  | .mailbox m => mailboxRuns e m
  | .group name members after =>
    nameRuns e name ++ members.toList.flatMap (groupRuns e) ++ commentRuns after

def formRuns (e : Wire.Encoding) : Wire.AddressForm → List (List EncodedWord.Display)
  | .mailbox m => mailboxRuns e m
  | .mailboxList xs => seriesRuns (mailboxRuns e) xs
  | .address a => addressRuns e a
  | .addressList xs => seriesRuns (addressRuns e) xs

/-- Tie a concrete address derivation, including its choice of outer
production, to the dependent field witness. -/
def sameAddress (e : Wire.Encoding) (f : Wire.AddressForm) :
    (r : Message.Rule) → r.Witness → Prop
  | .from_, a | .sender, a | .destinations, a => f.meaning e = a
  | .blind, .addresses a more => f.meaning e = .addressList a more
  | _, _ => False

/-- Obsolete References/In-Reply-To can interleave phrases and IDs. Collect
maximal phrase runs between IDs, since consecutive phrase derivations can
otherwise split one atom or separate two encoded-words at a fold. -/
def replyPhrases (items : List ReplyItem) : List Octets :=
  let groups := items.splitOnP fun | .id _ => true | _ => false
  groups.filterMap fun xs => if xs.isEmpty then none else some (xs.flatMap fun
    | .phrase p => p.surface.bytes
    | .id _ => [])

def phraseSpan : (r : Message.Rule) → r.Witness → Octets → Prop
  | .keywords, k, span => span ∈ k.phraseBytes
  | .replies, .obsolete items, span => span ∈ replyPhrases items
  | _, _, _ => False

/-- Only CFWS claims at this production level. Identifier, address and
quoted-string internals are separate lexical leaves. Received is excluded. -/
def outerClaims : (r : Message.Rule) → r.Witness → List Claim
  | .date, d => d.surface.claims
  | .id, id => id.surface.claims
  | .replies, ids => ids.surface.claims
  | .path, p => p.surface.claims
  | .keywords, k => k.surface.claims
  | .blind, .blank ws => (Surface.optional Surface.cfws ws).claims
  | .blind, .obsolete slots ws => (Message.Blind.emptySlots slots ws).claims
  | _, _ => []

/-- Display observations bind to a header occurrence and an authorized
production on the original bytes. -/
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
      phraseSpan h.raw.tag.rule h.witness (name.piece q.alphabet).source →
      ds ∈ nameRuns q.alphabet name → At q wire v h ds
  | comment {h ds} (ws : Wire.CFWS) : Reads q wire v → h ∈ v.message.layout.headers →
      (ws.piece q.alphabet).valid q.production →
      ⟨.cfws, (ws.piece q.alphabet).source, []⟩ ∈ outerClaims h.raw.tag.rule h.witness →
      ds ∈ commentRuns (some ws) → At q wire v h ds

end Silmaril.Formats.Email.Eml.Display
