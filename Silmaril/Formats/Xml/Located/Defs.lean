module

public import Silmaril.Formats.Xml.Adapter.Defs
public import Silmaril.Formats.Parser.Refinement.Defs
public import Silmaril.Prelude.Span.Defs

@[expose] public section

/-!
# Located XML CSTs

This module exposes a small, explicitly covered XML profile.  A witness is an
accepted XML document with one empty root element, no declaration, doctype,
comments, processing instructions, attributes, namespaces, or child nodes.
Bytes before and after the root are retained as trivia.  The root span is built
from those source bytes and is never recovered from an AST serialization.
-/

namespace Silmaril.Formats.Xml

open Silmaril.Formats.Parser
open Silmaril.Span
open Silmaril.Formats.Xml.Adapter

/-- XML whitespace represented in retained source bytes. -/
def isTriviaByte (b : UInt8) : Bool := b == 0x20 || b == 0x09 || b == 0x0A || b == 0x0D

/-- A located witness for the covered empty-root profile. -/
structure LocatedWitness where
  source : Bytes
  document : Document
  leadingTrivia : Bytes
  rootBytes : Bytes
  trailingTrivia : Bytes
  rootSpan : Span.Absolute := ⟨leadingTrivia.length, rootBytes.length⟩
  source_eq_parts : source = leadingTrivia ++ rootBytes ++ trailingTrivia
  root_slice : (source.drop rootSpan.start).take rootSpan.length = rootBytes
  accepted : parse? source = some document
  root_fits : rootSpan.Fits source.length
  leading_trivia : ∀ b ∈ leadingTrivia, isTriviaByte b
  trailing_trivia : ∀ b ∈ trailingTrivia, isTriviaByte b
  profile :
    document.xmlDecl.isNone ∧ document.doctype.isNone ∧ document.prolog.isEmpty ∧
      document.epilog.isEmpty ∧ document.root.attributes.isEmpty ∧
      document.root.namespaces.isEmpty ∧ document.root.children.isEmpty

/-- The source relation of the located profile. -/
def locatedRel (source : Bytes) (document : Document) : Prop :=
  ∃ w : LocatedWitness, w.source = source ∧ w.document = document

/-- The located witness span retains source, AST, and the source-derived position. -/
def locatedCST : ParseCST Bytes Document where
  Cst := LocatedWitness
  yield w := w.source
  ast w := w.document

/-- Every located witness is accepted by the existing XML parser relation. -/
theorem locatedRel_sound {source : Bytes} {document : Document}
    (h : locatedRel source document) : xmlRel source document := by
  rcases h with ⟨w, rfl, rfl⟩
  exact w.accepted

/-- The located relation is the support of the concrete located CST. -/
theorem locatedRel_eq_support : locatedRel = ParseCST.support locatedCST := by
  rfl

/-- The located parser as a generic parser object. -/
def locatedParserObj : ParserObj := ⟨Document, locatedRel⟩

/-- The concrete located XML CST as a fixed-endpoint witness span. -/
def locatedSpan : ParseCST Bytes Document := locatedCST

/-- A fixture with meaningful leading and trailing padding. -/
def fixture : Bytes := [0x20, 0x20, 0x3C, 0x61, 0x2F, 0x3E, 0x0A]

def fixtureDoc : Document :=
  { xmlDecl := none
    doctype := none
    prolog := []
    root := .mk ⟨none, "a"⟩ ⟨none, "a"⟩ [] [] []
    epilog := [] }

theorem fixture_parse : parse? fixture = some fixtureDoc := by rfl

/-- The fixture's root is located from the original bytes and its padding is retained. -/
def fixtureWitness : LocatedWitness :=
  { source := fixture
    document := fixtureDoc
    leadingTrivia := [0x20, 0x20]
    rootBytes := [0x3C, 0x61, 0x2F, 0x3E]
    trailingTrivia := [0x0A]
    source_eq_parts := by decide
    root_slice := by decide
    accepted := fixture_parse
    root_fits := by change 6 ≤ 7; decide
    leading_trivia := by decide
    trailing_trivia := by decide
    profile := by decide }

theorem fixture_root_span : fixtureWitness.rootSpan = ⟨2, 4⟩ := by rfl

theorem fixture_trivia : fixtureWitness.leadingTrivia = [0x20, 0x20] ∧
    fixtureWitness.trailingTrivia = [0x0A] := by constructor <;> rfl

end Silmaril.Formats.Xml
