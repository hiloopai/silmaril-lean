module

public import SqliteCreate.Session.Lex
public import Silmaril.Formats.Sqlite.Sql.Keywords.Defs

/-! Reusable identifier admission for the SQLite session parser.

The concrete parser still owns token boundaries through `Lex.word` and quote
parsers.  This module factors only the shared identifier/name admission choices:
full SQLite keyword rejection for ordinary schema identifiers, and the narrower
contextual reservation used by savepoint names.
-/

@[expose] public section

namespace SqliteSession.Identifier

open Std.Internal.Parsec Std.Internal.Parsec.String
open SqliteSession.Lex

/-- Diagnostic used by both full-keyword and contextual-reservation refusals. -/
public def quoteKeywordDiagnostic (name : String) : String :=
  s!"quote keyword used as a name: {name}"

/-- Full SQLite keyword recognition for ordinary table and column identifiers. -/
public def recognizedKeyword (name : String) : Bool :=
  Silmaril.Formats.Sqlite.Sql.Keywords.recognizesString name

/-- Lemon's `nm` accepts some keywords at savepoints through JOIN_KW and ID
fallback.  This is the contextual reserved subset that remains inadmissible as a
bare savepoint name in this shell profile.  It is intentionally separate from
`recognizedKeyword`, which is the full SQLite keyword recognizer. -/
public def savepointReservedWords : List String := (
  "add all alter and as autoincrement between case check collate commit constraint create " ++
  "default deferrable delete distinct drop else escape except exists foreign from group " ++
  "having in index insert intersect into is isnull join limit not nothing notnull null on " ++
  "or order primary references returning select set table then to transaction union unique " ++
  "update using values when where").splitOn " "

/-- Contextual reservation for a bare savepoint name. -/
public def savepointReserved (name : String) : Bool :=
  savepointReservedWords.contains name.toLower

/-- Bare words that start table constraints in stored `CREATE TABLE` SQL, not
ordinary column identifiers in the immutable-schema reader. -/
public def tableConstraintWords : List String :=
  ["constraint", "primary", "unique", "check", "foreign"]

public def tableConstraintStart (name : String) : Bool :=
  tableConstraintWords.contains name.toLower

/-- Bare-word admission.  `normalize` lets a context choose whether the classifier
sees raw spelling (the shared SQLite `KeywordSet` already folds ASCII) or a
context-local spelling such as lowercase savepoint reservations. -/
public structure BareRule where
  normalize : String → String := id
  rejects : String → Bool := fun _ => false
  diagnostic : String → String := quoteKeywordDiagnostic

public def BareRule.parse (rule : BareRule) : Parser String := do
  let name ← word
  if rule.rejects (rule.normalize name) then fail (rule.diagnostic name)
  return name

public inductive QuoteBody where
  /-- A doubled closing delimiter is literal text, as in SQLite `'x''y'` or `"a""b"`. -/
  | doubledSame
  /-- Read until the first closer.  SQLite bracket names use this behavior here. -/
  | untilClose

/-- A quoted-name admission form.  `allowEmpty` keeps ordinary identifiers stricter
than SQLite savepoint names, which accept empty quoted names. -/
public structure QuotedRule where
  opener : Char
  closer : Char
  body : QuoteBody
  allowEmpty : Bool := true
  emptyDiagnostic : String := "empty identifier"

public def QuotedRule.parse (rule : QuotedRule) : Parser String := do
  skipChar rule.opener
  let text ← match rule.body with
    | .doubledSame =>
      manyChars (attempt (skipChar rule.closer *> pchar rule.closer) <|> satisfy (· != rule.closer))
    | .untilClose =>
      manyChars (satisfy (· != rule.closer))
  symbol rule.closer
  if !rule.allowEmpty && text.isEmpty then fail rule.emptyDiagnostic
  return text

public def sameQuoted (q : Char) (allowEmpty : Bool) : QuotedRule where
  opener := q
  closer := q
  body := .doubledSame
  allowEmpty := allowEmpty

public def doubleQuoted (allowEmpty : Bool) : QuotedRule :=
  sameQuoted '"' allowEmpty

public def singleQuoted : QuotedRule :=
  sameQuoted '\'' true

public def backtickQuoted : QuotedRule :=
  sameQuoted '`' true

public def bracketQuotedWith (allowEmpty : Bool) : QuotedRule where
  opener := '['
  closer := ']'
  body := .untilClose
  allowEmpty := allowEmpty

public def bracketQuoted : QuotedRule :=
  bracketQuotedWith true

/-- One parser context's identifier policy: optional quoted forms plus bare-word
admission/fallback.  If the next character is not one of this context's quote
openers, parsing falls back to the bare-word parser. -/
public structure Profile where
  bare : BareRule
  quoted : List QuotedRule

public def Profile.parse (profile : Profile) : Parser String := do
  match ← peek? with
  | some c =>
    match profile.quoted.find? (fun rule => rule.opener == c) with
    | some rule => rule.parse
    | none => profile.bare.parse
  | none => profile.bare.parse

/-- Ordinary schema identifiers reject the full SQLite keyword set when bare and
accept nonempty double-quoted names. -/
public def ordinaryProfile : Profile where
  bare := { rejects := recognizedKeyword }
  quoted := [doubleQuoted false]

/-- Savepoint names reject only the contextually reserved bare subset and accept
SQLite's string, identifier, backtick and bracket quoting forms, including empty
quoted names. -/
public def savepointProfile : Profile where
  bare := { normalize := fun name => name.toLower, rejects := savepointReservedWords.contains }
  quoted := [doubleQuoted true, singleQuoted, backtickQuoted, bracketQuoted]

/-- Stored immutable-schema identifiers accept SQLite identifier quoting forms but
reject bare words that begin unsupported table constraints in that parser
context. -/
public def schemaProfile : Profile where
  bare := {
    normalize := fun name => name.toLower
    rejects := tableConstraintWords.contains
    diagnostic := fun _ => "unsupported table constraint" }
  quoted := [doubleQuoted false, sameQuoted '`' false, bracketQuotedWith false]

public def ordinary : Parser String :=
  ordinaryProfile.parse

public def savepoint : Parser String :=
  savepointProfile.parse

public def schema : Parser String :=
  schemaProfile.parse

public theorem ordinary_eq_profile : ordinary = ordinaryProfile.parse := rfl

public theorem savepoint_eq_profile : savepoint = savepointProfile.parse := rfl

public theorem schema_eq_profile : schema = schemaProfile.parse := rfl

end SqliteSession.Identifier
