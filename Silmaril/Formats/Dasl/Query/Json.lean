module

public import Silmaril.Formats.Dasl.Query.Thms
public import Silmaril.Formats.Dasl.Json.Source.Thms
public import Silmaril.Formats.Json.Dasl.Thms
public import Silmaril.Formats.JsonWire.Encoding.Thms

/-! Equality layers for JSON and its DASL representation.

`AstEquivalent` compares parsed JSON trees. `Parsed` records what
`JsonWire.parse?` returns for source bytes. `Normalized` states that source
bytes equal the deterministic printer output for one tree. `ByteEquivalent`
compares the original byte sequences. The predicates are separate because
whitespace, number spelling, object-member order and duplicate members are
observable at different layers.
-/

@[expose] public section

namespace Silmaril.Formats.Dasl.Query.Json

open Silmaril.Formats
open Silmaril.Formats.Dasl
open Silmaril.Formats.JsonWire
open Silmaril.Formats.JsonDasl

abbrev Ast := JsonWire.Ast JsonWire.Decimal
abbrev Bytes := Silmaril.Formats.Bytes

def AstEquivalent (left right : Ast) : Prop := left = right

def ByteEquivalent (left right : Bytes) : Prop := left = right

def Parsed (source : Bytes) (ast : Ast) : Prop := JsonWire.parse? source = some ast

def normalize (ast : Ast) : Bytes := JsonWire.encode ast

def Normalized (source : Bytes) (ast : Ast) : Prop := source = normalize ast

def toDasl (ast : Ast) : Dasl.Value := JsonDasl.rfc.encode ast

def DaslEquivalent (left right : Dasl.Value) : Prop := left = right

def SourceDaslEquivalent (source : Bytes) (value : Dasl.Value) : Prop :=
  ∃ ast, Parsed source ast ∧ DaslEquivalent (toDasl ast) value

abbrev SourceBytes := Silmaril.KBytes
abbrev SourceMode := Silmaril.Formats.Dasl.Json.Source.Mode

def SourceDocumentEquivalent (source : SourceBytes) (mode : SourceMode)
    (value : Dasl.Value) : Prop := Silmaril.Formats.Dasl.Json.Source.Document source mode value

theorem sourceDocumentEquivalent_of_document {source : SourceBytes} {mode : SourceMode}
    {value : Dasl.Value}
    (document : Silmaril.Formats.Dasl.Json.Source.Document source mode value) :
    SourceDocumentEquivalent source mode value := document

theorem normalize_is_normalized (ast : Ast) : Normalized (normalize ast) ast := rfl

theorem parse_normalized (ast : Ast) : Parsed (normalize ast) ast :=
  JsonWire.parse_encode ast

theorem sourceDaslEquivalent_of_ast {source : Bytes} {ast : Ast}
    (parsed : Parsed source ast) : SourceDaslEquivalent source (toDasl ast) :=
  ⟨ast, parsed, rfl⟩

theorem astEquivalent_of_byteEquivalent {left right : Bytes} (same : ByteEquivalent left right)
    {leftAst rightAst : Ast} (leftParsed : Parsed left leftAst)
    (rightParsed : Parsed right rightAst) : AstEquivalent leftAst rightAst := by
  unfold ByteEquivalent at same
  unfold Parsed at leftParsed rightParsed
  rw [same] at leftParsed
  exact Option.some.inj (leftParsed.symm.trans rightParsed)

theorem normalized_bytes_eq_of_astEquivalent {left right : Ast}
    (same : AstEquivalent left right) : normalize left = normalize right := congrArg normalize same

theorem dasl_equivalent_of_astEquivalent {left right : Ast} (same : AstEquivalent left right) :
    DaslEquivalent (toDasl left) (toDasl right) := congrArg toDasl same

theorem astEquivalent_of_daslEquivalent {left right : Ast}
    (same : DaslEquivalent (toDasl left) (toDasl right)) : AstEquivalent left right := by
  unfold DaslEquivalent toDasl at same
  have leftDecoded := JsonDasl.rfc.recovers left
  have rightDecoded := JsonDasl.rfc.recovers right
  rw [← same] at rightDecoded
  exact Option.some.inj (leftDecoded.symm.trans rightDecoded)

end Silmaril.Formats.Dasl.Query.Json

end
