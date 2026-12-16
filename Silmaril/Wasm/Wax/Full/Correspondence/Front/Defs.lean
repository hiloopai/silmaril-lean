module

public import Silmaril.Wasm.Wax.Full.Correspondence.Interfaces.Defs
public import Silmaril.Wasm.Wax.Full.Parse.Fields.Defs

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Correspondence

/-- Local obligations for the three stages. The parser need only handle
lexical images, and the specializer need only handle raw grammar images. -/
structure FrontStages (g : Grammar) : Prop where
  lexical : ∀ s ts, lexString s = .ok ts ↔ g.tokens s ts
  parser : ∀ {s ts}, g.tokens s ts → ∀ a, parseTokens ts = .ok a ↔ g.fields ts a
  specialize : ∀ {s raw}, g.raw s raw → ∀ o a,
    Full.specialize o.defines raw = .ok a ↔ g.specializes o raw a

open Parse.Fields in
/-- Partial lexer and partial field grammar for WAX 0.3.0. Token choices use local longest-match
obligations. The final EOF is zero-width at the byte length of the spelling.
Block comments are absent. The caller supplies the specialization relation. -/
def partialFieldGrammar (selection : Options → Source → Source → Prop) : Correspondence.Grammar where
  tokens s ts := ∃ xs, Lexemes (source s.toList) 0 xs ∧
    ts.toList = xs ++ [⟨.eof,⟨s.toUTF8.size,s.toUTF8.size⟩⟩]
  fields ts raw := ∃ xs l, Body (WithLiterals Simple) xs raw ∧ ts.toList = xs ++ [⟨.eof,l⟩]
  specializes := selection

end Silmaril.Wasm.Wax.Full.Correspondence
