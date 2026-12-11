module

public import Silmaril.Logic.Lem.Surface.Lexer.Thms
public import Silmaril.Logic.Lem.Surface.Parser.Grammar.Defs
public import Silmaril.Logic.Lem.Surface.Parser.Expressions
import Silmaril.Proofs.Logic.Lem.Surface.Parser.Literals

/-! # Literal expressions and patterns from source -/

public section
namespace Silmaril.Logic.Lem.Surface.Parser
open Lexer

/-- A single literal and EOF parse with the same span and payload in both grammars. -/
theorem literal_eof (l : Literal) (s u : Span) (g g' : Gap) :
    let ts := #[⟨.literal l, s, g⟩, ⟨.eof, u, g'⟩]
    Reads expr ts 0 ⟨s, .lit l⟩ 1 ∧ Reads pat ts 0 ⟨s, .lit l⟩ 1 :=
  Proofs.Logic.Lem.Surface.Parser.literal_eof l s u g g'

/-- A quoted body with the bytes of a Lean string produces the corresponding
literal expression and pattern at the whole source span. The directive reader
returns the spliced, still escaped spelling. All three stop at EOF. -/
theorem string_literal {xs raw decoded} (hd : StringBody xs raw (Literal.stringBytes decoded))
    (filename : String) :
    let source := String.ofList ('"' :: xs ++ ['"'])
    let l := Literal.str (String.ofList raw) decoded
    ∃ ts s, tokenize filename source = .ok ts ∧ s.start = {file := filename} ∧
      s.stop.offset = source.utf8ByteSize ∧ At ts 1 .eof ⟨s.stop,s.stop⟩ ∧
      Reads expr ts 0 ⟨s, .lit l⟩ 1 ∧ Reads pat ts 0 ⟨s, .lit l⟩ 1 ∧
      Reads stringVal ts 0 (String.ofList raw) 1 :=
  Proofs.Logic.Lem.Surface.Parser.string_literal hd filename

end Silmaril.Logic.Lem.Surface.Parser
