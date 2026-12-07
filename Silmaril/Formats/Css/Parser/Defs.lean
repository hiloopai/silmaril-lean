module

public import Silmaril.Formats.Css.Decode.Defs
public import Silmaril.Formats.Css.Tokenizer.Defs

/-! # The CSS Syntax Level 3 parser (§5) and its byte adapters

The algorithms of §5.5 over the token stream of §5.3, and the entry points of
§5.4. Each `consume…` definition is named after the §5.5 algorithm it follows.

The token stream is the state of a `StateM`: its remaining located tokens (the
`index` of §5.3 is the length already dropped), and the diagnostics so far.
"mark" and "restore a mark" save and reinstate the remaining tokens. `nested`,
the stop token and the context are explicit arguments.

Mutual recursion is bounded by `fuel`. Every loop iteration consumes a token
and every nesting level consumes its opening token for at most three units of
fuel, so `4 * tokens.length + 4` suffices (an argument, not a proof here);
running out is reported as `DiagnosticKind.fuelExhausted`, and the tests check
that it does not occur, including on deeply nested input.

One step deviates from the letter of the pinned snapshot. §5.5.5 "Consume a
block's contents" returns `rules` at `<EOF-token>` and `<}-token>` without
appending the pending list `decls`, which would discard the declarations of
every block whose last item is a declaration (`a { color: red }` would have
none). `consumeBlockContents` appends a nonempty `decls` before returning,
which is what §5.5.3's treatment of the first item of a block presupposes.
See [docs/projects/css-syntax.md](../../../../docs/projects/css-syntax.md).

One diagnostic is added beyond the snapshot. §5.5.9 and §5.5.10 of the pinned
2026 text return a simple block or function at `<eof-token>` without a parse
error. The 2021 Candidate Recommendation Draft (§5.4.8, §5.4.9) made it one,
and so does this parser: each unclosed simple block or function reports
`eofInSimpleBlock` or `eofInFunction` at its opening token, once per nesting
level. Parse results are unaffected.
-/

@[expose] public section

namespace Silmaril.Formats.Css.Parser

open Silmaril.Formats.Css

/-- The token stream of §5.3, with the source text and the diagnostics so far. -/
structure Stream where
  tokens : List Located
  /-- The filtered code points the tokens were produced from. -/
  source : Array Char
  diagnostics : Array Diagnostic
  deriving Inhabited

abbrev P := StateM Stream

/-! ## Token stream operations (§5.3) -/

def next : P (Option Located) := return (← get).tokens.head?

def advance : P Unit := modify fun s => { s with tokens := s.tokens.tail }

/-- The offset of the next token, or the end of the source at EOF. -/
def offset : P Nat := do
  let s ← get
  return match s.tokens.head? with
    | some t => t.span.start
    | none => s.source.size

def report (kind : DiagnosticKind) : P Unit := do
  let pos ← offset
  modify fun s => { s with diagnostics := s.diagnostics.push ⟨kind, pos⟩ }

/-- Record a parse error at a given offset. -/
def reportAt (kind : DiagnosticKind) (pos : Nat) : P Unit :=
  modify fun s => { s with diagnostics := s.diagnostics.push ⟨kind, pos⟩ }

def discardWhitespace : P Unit :=
  modify fun s => { s with tokens := s.tokens.dropWhile (·.token == .whitespace) }

def endOffset : P Nat := return (← get).source.size

/-! ## Helpers on component values -/

/-- ASCII case-insensitive match against a lowercase ASCII string. -/
def asciiMatches (s : String) (lower : String) : Bool := s.toList.map Char.toLower == lower.toList

/-- A custom property name: it starts with `--`. -/
def isCustomName (s : String) : Bool := s.toList.take 2 == ['-', '-']

def isWhitespaceValue : ComponentValue → Bool
  | .preserved .whitespace => true
  | _ => false

/-- The source text of a span. -/
def sourceText (source : Array Char) (span : Span) : String :=
  String.ofList ((source.extract span.start span.stop).toList)

/-- The span from the first to the last of a list of located items. -/
def coverSpan (items : List (ComponentValue × Span)) : Option Span :=
  match items.head?, items.getLast? with
  | some (_, a), some (_, b) => some ⟨a.start, b.stop⟩
  | _, _ => none

/-- §5.5.6: remove a trailing `!important` (with any whitespace around it). -/
def stripImportant (items : List (ComponentValue × Span)) : List (ComponentValue × Span) × Bool :=
  let rev := items.reverse
  let ws₁ := rev.takeWhile (isWhitespaceValue ·.1)
  match rev.drop ws₁.length with
  | (.preserved (.ident v), _) :: rest₁ =>
      if asciiMatches v "important" then
        let ws₂ := rest₁.takeWhile (isWhitespaceValue ·.1)
        match rest₁.drop ws₂.length with
        | (.preserved (.delim '!'), _) :: rest₂ => ((ws₁ ++ ws₂ ++ rest₂).reverse, true)
        | _ => (items, false)
      else (items, false)
  | _ => (items, false)

def trimTrailingWhitespace (items : List (ComponentValue × Span)) : List (ComponentValue × Span) :=
  (items.reverse.dropWhile (isWhitespaceValue ·.1)).reverse

/-- §5.5.3: the first two non-whitespace values are an ident starting with `--`
    and a colon. -/
def looksLikeCustomProperty (prelude : List ComponentValue) : Bool :=
  match prelude.filter (!isWhitespaceValue ·) with
  | .preserved (.ident name) :: .preserved .colon :: _ => isCustomName name
  | _ => false

/-- §5.5.6: a top-level `{}`-block together with any other non-whitespace value. -/
def braceBlockWithOthers (values : List ComponentValue) : Bool :=
  let isBrace : ComponentValue → Bool
    | .block .brace _ => true
    | _ => false
  values.any isBrace && (values.filter (!isWhitespaceValue ·)).length > 1

/-- The result of §5.5.3: a rule, nothing, or an invalid rule error. -/
inductive QualifiedResult where
  | rule (rule : Rule)
  | nothing
  | invalid
  deriving Inhabited

/-- §5.5.3: split the items of a block into the rule's declarations and child rules. -/
def qualifiedOfItems (prelude : List ComponentValue) (items : List BlockItem) : Rule :=
  let (decls, rest) := match items with
    | .declarations ds :: rest => (ds, rest)
    | _ => ([], items)
  let toRule : BlockItem → Rule
    | .declarations ds => .nestedDeclarations ds
    | .rule r => r
  .qualified prelude decls (rest.map toRule)

def flushDecls (rules : Array BlockItem) (decls : Array Declaration) : Array BlockItem :=
  if decls.isEmpty then rules else rules.push (.declarations decls.toList)

/-! ## Parser algorithms (§5.5) -/


/-! ### Component values (§5.5.7–§5.5.10)

These algorithms never consult rules or declarations, so they form their own
group. Callers supply fuel `4 * tokens + 4`: each nesting level costs three
units (the component value, its block and one loop step) and consumes at least
its opening token. -/

mutual

/-- §5.5.8 Consume a component value, with its span. `none` at EOF. -/
def consumeComponentValue : Nat → P (Option (ComponentValue × Span))
  | 0 => do report .fuelExhausted; return none
  | fuel + 1 => do
    match ← next with
    | none => return none
    | some t =>
      match t.token with
      | .openBrace => some <$> consumeSimpleBlock fuel .brace t.span.start
      | .openBracket => some <$> consumeSimpleBlock fuel .bracket t.span.start
      | .openParen => some <$> consumeSimpleBlock fuel .paren t.span.start
      | .function name => some <$> consumeFunction fuel name t.span.start
      | tok => do advance; return some (.preserved tok, t.span)

/-- §5.5.9 Consume a simple block; the next token is `kind.opening`. -/
def consumeSimpleBlock : Nat → BlockKind → Nat → P (ComponentValue × Span)
  | 0, kind, start => do report .fuelExhausted; return (.block kind [], ⟨start, start⟩)
  | fuel + 1, kind, start => do
    advance
    let (values, stop) ← consumeUntilClosing fuel kind.closing .eofInSimpleBlock start #[]
    return (.block kind values, ⟨start, stop⟩)

/-- §5.5.10 Consume a function; the next token is its `<function-token>`. -/
def consumeFunction : Nat → String → Nat → P (ComponentValue × Span)
  | 0, name, start => do report .fuelExhausted; return (.function name [], ⟨start, start⟩)
  | fuel + 1, name, start => do
    advance
    let (values, stop) ← consumeUntilClosing fuel .closeParen .eofInFunction start #[]
    return (.function name values, ⟨start, stop⟩)

/-- The loop of §5.5.9 and §5.5.10: component values up to the ending token,
    which is discarded, or EOF. Returns the values and the end offset. Reaching
    EOF reports `eofKind` at the offset `start` of the opening token (see the
    module documentation). -/
def consumeUntilClosing : Nat → Token → DiagnosticKind → Nat → Array ComponentValue →
    P (List ComponentValue × Nat)
  | 0, _, _, _, acc => do report .fuelExhausted; return (acc.toList, ← offset)
  | fuel + 1, closing, eofKind, start, acc => do
    match ← next with
    | none => do reportAt eofKind start; return (acc.toList, ← endOffset)
    | some t =>
      if t.token == closing then do advance; return (acc.toList, t.span.stop)
      else
        match ← consumeComponentValue fuel with
        | some (v, _) => consumeUntilClosing fuel closing eofKind start (acc.push v)
        | none => do reportAt eofKind start; return (acc.toList, ← endOffset)

/-- §5.5.7 Consume a list of component values, with an optional stop token. -/
def consumeListOfComponentValues : Nat → Option Token → Bool → Array (ComponentValue × Span) →
    P (List (ComponentValue × Span))
  | 0, _, _, acc => do report .fuelExhausted; return acc.toList
  | fuel + 1, stop, nested, acc => do
    match ← next with
    | none => return acc.toList
    | some t =>
      if some t.token == stop then return acc.toList
      else if t.token == .closeBrace then
        if nested then return acc.toList
        else do
          report .closeBraceInValue
          advance
          consumeListOfComponentValues fuel stop nested (acc.push (.preserved .closeBrace, t.span))
      else
        match ← consumeComponentValue fuel with
        | some v => consumeListOfComponentValues fuel stop nested (acc.push v)
        | none => return acc.toList

end

/-- Fuel for a component-value call on the current stream. -/
def valueFuel : P Nat := return 4 * (← get).tokens.length + 4

def componentValue : P (Option (ComponentValue × Span)) := do
  consumeComponentValue (← valueFuel)

def listOfComponentValues (stop : Option Token) (nested : Bool) : P (List (ComponentValue × Span)) := do
  consumeListOfComponentValues (← valueFuel) stop nested #[]

/-- §5.5.11 Consume the value of a `unicode-range` descriptor from its source
    text: tokenize with unicode ranges allowed, then consume a list of component
    values. Diagnostics of this second pass are not reported again. -/
def unicodeRangeValue (text : String) : List ComponentValue :=
  let toks := (Tokenizer.tokenize text.toList (unicodeRanges := true)).tokens
  let stream : Stream := ⟨toks, text.toList.toArray, #[]⟩
  ((listOfComponentValues none false).run' stream).map (·.1)

/-! ### Declarations (§5.5.6) -/

/-- §5.5.6 Consume the remnants of a bad declaration. -/
def consumeBadDeclarationRemnants : Nat → Bool → P Unit
  | 0, _ => report .fuelExhausted
  | fuel + 1, nested => do
    match ← next with
    | none => return
    | some t =>
      match t.token with
      | .semicolon => advance
      | .closeBrace =>
          if nested then return
          else do advance; consumeBadDeclarationRemnants fuel nested
      | _ => do
          let _ ← componentValue
          consumeBadDeclarationRemnants fuel nested

/-- §5.5.6 Consume a declaration. -/
def consumeDeclaration (fuel : Nat) (nested : Bool) (ctx : Context) (validity : Validity) :
    P (Option Declaration) := do
  let finish (d : Declaration) : Option Declaration :=
    if validity.declaration ctx d then some d else none
  match ← next with
  | some { token := .ident name, .. } =>
    advance
    discardWhitespace
    match ← next with
    | some { token := .colon, .. } =>
      advance
      discardWhitespace
      let raw ← listOfComponentValues (some .semicolon) nested
      let (items, important) := stripImportant raw
      let items := trimTrailingWhitespace items
      let values := items.map (·.1)
      let source := (← get).source
      let textOf (xs : List (ComponentValue × Span)) : String :=
        match coverSpan xs with
        | some span => sourceText source span
        | none => ""
      if isCustomName name then
        return finish ⟨name, values, important, some (textOf items)⟩
      else if braceBlockWithOthers values then
        return none
      else if asciiMatches name "unicode-range" then
        return finish ⟨name, unicodeRangeValue (textOf raw), important, none⟩
      else
        return finish ⟨name, values, important, none⟩
    | _ => do consumeBadDeclarationRemnants fuel nested; return none
  | _ => do consumeBadDeclarationRemnants fuel nested; return none

/-! ### Rules and blocks (§5.5.1–§5.5.5) -/

mutual

/-- §5.5.2 Consume an at-rule; the next token is an `<at-keyword-token>`. -/
def consumeAtRule : Nat → Bool → Context → Validity → P (Option Rule)
  | 0, _, _, _ => do report .fuelExhausted; return none
  | fuel + 1, nested, ctx, validity => do
    match ← next with
    | some { token := .atKeyword name, .. } =>
      advance
      atRulePrelude fuel name nested ctx validity #[]
    | _ => return none

/-- The prelude loop of §5.5.2. -/
def atRulePrelude : Nat → String → Bool → Context → Validity → Array ComponentValue →
    P (Option Rule)
  | 0, _, _, _, _, _ => do report .fuelExhausted; return none
  | fuel + 1, name, nested, ctx, validity, prelude => do
    let finish (r : Rule) : Option Rule := if validity.atRule ctx r then some r else none
    match ← next with
    | none => return finish (.atRule name prelude.toList none)
    | some t =>
      match t.token with
      | .semicolon => do advance; return finish (.atRule name prelude.toList none)
      | .closeBrace =>
          if nested then return finish (.atRule name prelude.toList none)
          else do
            advance
            atRulePrelude fuel name nested ctx validity (prelude.push (.preserved .closeBrace))
      | .openBrace => do
          let items ← consumeBlock fuel (.atRule name) validity
          return finish (.atRule name prelude.toList (some items))
      | _ =>
          match ← componentValue with
          | some (v, _) => atRulePrelude fuel name nested ctx validity (prelude.push v)
          | none => return finish (.atRule name prelude.toList none)

/-- §5.5.3 Consume a qualified rule. -/
def consumeQualifiedRule : Nat → Option Token → Bool → Context → Validity → Array ComponentValue →
    P QualifiedResult
  | 0, _, _, _, _, _ => do report .fuelExhausted; return .nothing
  | fuel + 1, stop, nested, ctx, validity, prelude => do
    match ← next with
    | none => do report .eofInQualifiedRule; return .nothing
    | some t =>
      if some t.token == stop then do report .stopInQualifiedRule; return .nothing
      else
        match t.token with
        | .closeBrace => do
            report .closeBraceInQualifiedRule
            if nested then return .nothing
            else do
              advance
              consumeQualifiedRule fuel stop nested ctx validity (prelude.push (.preserved .closeBrace))
        | .openBrace =>
            if looksLikeCustomProperty prelude.toList then
              if nested then do
                consumeBadDeclarationRemnants (← valueFuel) true
                return .nothing
              else do
                let _ ← consumeBlock fuel .qualifiedRule validity
                return .nothing
            else do
              let items ← consumeBlock fuel .qualifiedRule validity
              let rule := qualifiedOfItems prelude.toList items
              return if validity.qualifiedRule ctx rule then .rule rule else .invalid
        | _ =>
            match ← componentValue with
            | some (v, _) => consumeQualifiedRule fuel stop nested ctx validity (prelude.push v)
            | none => return .nothing

/-- §5.5.4 Consume a block; the next token is `{`. -/
def consumeBlock : Nat → Context → Validity → P (List BlockItem)
  | 0, _, _ => do report .fuelExhausted; return []
  | fuel + 1, ctx, validity => do
    advance
    let items ← consumeBlockContents fuel ctx validity #[] #[]
    advance
    return items

/-- §5.5.5 Consume a block's contents (with the flush at the end described in
    the module documentation). -/
def consumeBlockContents : Nat → Context → Validity → Array BlockItem → Array Declaration →
    P (List BlockItem)
  | 0, _, _, rules, decls => do report .fuelExhausted; return (flushDecls rules decls).toList
  | fuel + 1, ctx, validity, rules, decls => do
    match ← next with
    | none => return (flushDecls rules decls).toList
    | some t =>
      match t.token with
      | .whitespace | .semicolon => do
          advance
          consumeBlockContents fuel ctx validity rules decls
      | .closeBrace => return (flushDecls rules decls).toList
      | .atKeyword _ => do
          let rules := flushDecls rules decls
          match ← consumeAtRule fuel true ctx validity with
          | some r => consumeBlockContents fuel ctx validity (rules.push (.rule r)) #[]
          | none => consumeBlockContents fuel ctx validity rules #[]
      | _ => do
          let mark ← get
          match ← consumeDeclaration fuel true ctx validity with
          | some d => consumeBlockContents fuel ctx validity rules (decls.push d)
          | none => do
              set mark
              match ← consumeQualifiedRule fuel (some .semicolon) true ctx validity #[] with
              | .nothing => consumeBlockContents fuel ctx validity rules decls
              | .invalid => consumeBlockContents fuel ctx validity (flushDecls rules decls) #[]
              | .rule r =>
                  consumeBlockContents fuel ctx validity ((flushDecls rules decls).push (.rule r)) #[]

end

/-- §5.5.1 Consume a stylesheet's contents. -/
def consumeStylesheetContents : Nat → Validity → Array Rule → P (List Rule)
  | 0, _, rules => do report .fuelExhausted; return rules.toList
  | fuel + 1, validity, rules => do
    match ← next with
    | none => return rules.toList
    | some t =>
      match t.token with
      | .whitespace | .cdo | .cdc => do
          advance
          consumeStylesheetContents fuel validity rules
      | .atKeyword _ => do
          match ← consumeAtRule fuel false .stylesheet validity with
          | some r => consumeStylesheetContents fuel validity (rules.push r)
          | none => consumeStylesheetContents fuel validity rules
      | _ => do
          match ← consumeQualifiedRule fuel none false .stylesheet validity #[] with
          | .rule r => consumeStylesheetContents fuel validity (rules.push r)
          | _ => consumeStylesheetContents fuel validity rules

/-- Fuel for a rule-level call on the current stream. -/
def ruleFuel : P Nat := return 4 * (← get).tokens.length + 4

/-! ## Entry points over code points (§5.4)

Inputs are filtered code points (§3.3). Each entry point returns its result
with the tokenizer's and parser's diagnostics, ordered by offset. -/

/-- A result with the parse errors met while producing it. -/
structure Parsed (α : Type) where
  value : α
  diagnostics : List Diagnostic
  deriving Repr

/-- Normalize code points into a token stream (§5.4) and run a parser on it. -/
def run {α : Type} (chars : List Char) (p : P α) : Parsed α :=
  let tokenized := Tokenizer.tokenize chars
  let (value, s) := p.run ⟨tokenized.tokens, chars.toArray, #[]⟩
  ⟨value, (tokenized.diagnostics ++ s.diagnostics.toList).mergeSort (·.offset ≤ ·.offset)⟩

/-- §5.4.4 Parse a stylesheet's contents. -/
def parseStylesheetContents (chars : List Char) (validity := Validity.generic) : Parsed (List Rule) :=
  run chars do consumeStylesheetContents (← ruleFuel) validity #[]

/-- §5.4.3 Parse a stylesheet, from code points (the location is not modelled). -/
def parseStylesheet (chars : List Char) (validity := Validity.generic) : Parsed Stylesheet :=
  let r := parseStylesheetContents chars validity
  ⟨⟨r.value⟩, r.diagnostics⟩

/-- §5.4.5 Parse a block's contents. `context` is the construct whose block it is. -/
def parseBlockContents (chars : List Char) (context := Context.qualifiedRule)
    (validity := Validity.generic) : Parsed (List BlockItem) :=
  run chars do consumeBlockContents (← ruleFuel) context validity #[] #[]

/-- §5.4.6 Parse a rule. `none` is a syntax error. -/
def parseRule (chars : List Char) (validity := Validity.generic) : Parsed (Option Rule) :=
  run chars do
    discardWhitespace
    let rule ← match ← next with
      | none => pure none
      | some { token := .atKeyword _, .. } => do consumeAtRule (← ruleFuel) false .stylesheet validity
      | some _ => do
          match ← consumeQualifiedRule (← ruleFuel) none false .stylesheet validity #[] with
          | .rule r => pure (some r)
          | _ => pure none
    discardWhitespace
    match ← next with
    | none => return rule
    | some _ => return none

/-- §5.4.7 Parse a declaration. `none` is a syntax error. -/
def parseDeclaration (chars : List Char) (context := Context.qualifiedRule)
    (validity := Validity.generic) : Parsed (Option Declaration) :=
  run chars do
    discardWhitespace
    consumeDeclaration (← ruleFuel) false context validity

/-- §5.4.8 Parse a component value. `none` is a syntax error. -/
def parseComponentValue (chars : List Char) : Parsed (Option ComponentValue) :=
  run chars do
    discardWhitespace
    match ← componentValue with
    | none => return none
    | some (v, _) =>
      discardWhitespace
      match ← next with
      | none => return some v
      | some _ => return none

/-- §5.4.9 Parse a list of component values. -/
def parseListOfComponentValues (chars : List Char) : Parsed (List ComponentValue) :=
  run chars do return (← listOfComponentValues none false).map (·.1)

/-- The loop of §5.4.10. -/
def commaGroups : Nat → Array (List ComponentValue) → P (List (List ComponentValue))
  | 0, groups => do report .fuelExhausted; return groups.toList
  | fuel + 1, groups => do
    match ← next with
    | none => return groups.toList
    | some _ => do
        let group ← listOfComponentValues (some .comma) false
        advance
        commaGroups fuel (groups.push (group.map (·.1)))

/-- §5.4.10 Parse a comma-separated list of component values. -/
def parseCommaSeparatedListOfComponentValues (chars : List Char) :
    Parsed (List (List ComponentValue)) :=
  run chars do commaGroups (← ruleFuel) #[]

end Silmaril.Formats.Css.Parser
