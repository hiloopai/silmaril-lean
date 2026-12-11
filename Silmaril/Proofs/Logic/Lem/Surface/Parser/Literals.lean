module

public import Silmaril.Logic.Lem.Surface.Lexer.Thms
public import Silmaril.Logic.Lem.Surface.Parser.Grammar.Defs
public import Silmaril.Logic.Lem.Surface.Parser.Expressions
import all Silmaril.Logic.Lem.Surface.Parser.Expressions
import all Silmaril.Logic.Lem.Surface.Parser.Patterns
import all Silmaril.Logic.Lem.Surface.Parser.Basic
import all Silmaril.Logic.Lem.Surface.Lexer.Defs

public section
namespace Silmaril.Proofs.Logic.Lem.Surface.Parser

open Silmaril.Logic.Lem.Surface Silmaril.Logic.Lem.Surface.Parser Lexer

theorem literal_eof (l : Literal) (s u : Span) (g g' : Gap) :
    let ts := #[⟨.literal l, s, g⟩, ⟨.eof, u, g'⟩]
    Reads expr ts 0 ⟨s, .lit l⟩ 1 ∧ Reads pat ts 0 ⟨s, .lit l⟩ 1 := ⟨rfl, rfl⟩

theorem string_literal {xs raw decoded} (hd : StringBody xs raw (Literal.stringBytes decoded))
    (filename : String) :
    let source := String.ofList ('"' :: xs ++ ['"'])
    let l := Literal.str (String.ofList raw) decoded
    ∃ ts s, tokenize filename source = .ok ts ∧ s.start = {file := filename} ∧
      s.stop.offset = source.utf8ByteSize ∧ At ts 1 .eof ⟨s.stop,s.stop⟩ ∧
      Reads expr ts 0 ⟨s, .lit l⟩ 1 ∧ Reads pat ts 0 ⟨s, .lit l⟩ 1 ∧
      Reads stringVal ts 0 (String.ofList raw) 1 := by
  have he : (Literal.stringBytes decoded).toByteArray = decoded.toByteArray := by
    apply ByteArray.ext
    simp [Literal.stringBytes, String.toUTF8]
  have hv : String.fromUTF8? (Literal.stringBytes decoded).toByteArray = some decoded := by
    rw [he, String.fromUTF8?, dite_eq_left decoded.isValidUTF8]
    rfl
  obtain ⟨q, hq, ht⟩ := hd.tokenize filename
  rw [hv] at ht
  let s : Span := ⟨{file := filename},q⟩
  let l := Literal.str (String.ofList raw) decoded
  let ts : Array Token := #[⟨.literal l,s,.adjacent⟩, ⟨.eof,⟨q,q⟩,.adjacent⟩]
  have hs : tokenize filename (String.ofList ('"' :: xs ++ ['"'])) = .ok ts := by
    cases h : tokenize filename _ <;> rw [h] at ht
    · cases ht
    · exact congrArg Except.ok (Option.some.inj ht)
  obtain ⟨hx,hp⟩ := literal_eof l s ⟨q,q⟩ .adjacent .adjacent
  exact ⟨ts, s, hs, rfl, hq, ⟨.adjacent,rfl⟩, hx, hp, rfl⟩

end Silmaril.Proofs.Logic.Lem.Surface.Parser
