module

import Silmaril.Logic.Lem.Surface.Parser.Source.Thms
import Silmaril.Logic.Lem.Surface.Parser.Literals.Thms
import all Silmaril.Logic.Lem.Surface.Defs
import all Silmaril.Logic.Lem.Surface.Lexer.Defs
import all Silmaril.Logic.Lem.Surface.Parser.Basic
import all Silmaril.Logic.Lem.Surface.Parser.Types
import all Silmaril.Logic.Lem.Surface.Parser.Declarations
meta import Lean.Elab.Term
meta import Lean.Util.CollectAxioms

/-! # Checked whole-file examples and transitive axiom audit -/

namespace Silmaril.Proofs.Logic.Lem.Surface.Parser.Examples

open Silmaril.Logic.Lem.Surface Silmaril.Logic.Lem.Surface.Parser

private def src := "module M = struct val x : v (1 + 2) ;; end import M"

/-- Discharge both premises on a concrete file, then obtain a derivation
for the resulting tree without implementing a second parser. -/
private theorem nested : ∃ ts f, Lexer.tokenize "demo.lem" src = .ok ts ∧
    parseFileNamed "demo.lem" src = .ok f ∧ Series Eq (ModuleItem ts) 0 f.decls (ts.size-1) := by
  have parsed : (parseFileNamed "demo.lem" src).toOption.isSome = true := by cbv
  have fragment : (Lexer.tokenize "demo.lem" src).toOption.any moduleFragment = true := by cbv
  cases h : parseFileNamed "demo.lem" src with
  | error => rw [h] at parsed; cases parsed
  | ok f =>
    obtain ⟨_,_,_,ts,_,hl,_⟩ := parseFileNamed_output h
    rw [hl] at fragment
    exact ⟨ts, f, hl, rfl, (parseFileNamed_modules hl fragment h).2.2.2⟩

private def span (a b : Nat) : Span :=
  ⟨⟨"f.lem",a,1,a+1⟩,⟨"f.lem",b,1,b+1⟩⟩

private def tokens : Array Lexer.Token :=
  #[⟨.sym "let",span 0 3,.adjacent⟩,⟨.name "f",span 4 5,.space⟩,⟨.name "x",span 6 7,.space⟩,
    ⟨.sym "=",span 8 9,.space⟩,⟨.name "x",span 10 11,.space⟩,⟨.eof,span 11 11,.adjacent⟩]

private def paramX : Pattern := ⟨span 6 7,.app ⟨⟨span 6 7,"x"⟩,[]⟩ []⟩
private def bodyX : Expr := ⟨span 10 11,.ident ⟨⟨span 10 11,"x"⟩,[]⟩⟩
private def functionF : Decl := ⟨span 0 11,
  .value (.plain .all ⟨.function ⟨span 4 5,"f"⟩ [paramX],none,bodyX⟩)⟩

open Lexer in
private theorem identity_tokens :
    ScanSyntax {file := "f.lem"} .adjacent "let f x = x".toList (.ok tokens.toList) := by
  let p (n : Nat) := (span n n).start
  have ident (c : Char) (xs rest : List Char) (q : Position)
      (hi : c.isAlpha) (ha : xs.all identChar) (he : rest.head?.any identChar = false) :
      Lexical q (c::xs) rest (word (String.ofList (c::xs))) := by
    exact Lexical.ident q ⟨_,_,rfl,by simp [hi],ha⟩ he
  have sym : Lexical (p 8) ['='] [' ','x'] (.sym "=") := by
    apply Lexical.atom
    · simp [Ordinary,horizontal,List.IsPrefix]
    · have ha := Atom.symbolic (xs := []) (c := '=') (rest := [' ','x']) (by simp [opChar])
        (by simp [punctuation]) (by simp [NoPair,PairSymbol]) ⟨rfl,by simp [opChar]⟩
      simpa using ha
  have step {q g xs rest k ts} (h : Lexical q xs (' '::rest) k)
      (next : ScanSyntax (after (after q xs) [' ']) .space rest (.ok ts)) :
      ScanSyntax q g (xs ++ ' '::rest) (.ok (⟨k,⟨q,after q xs⟩,g⟩::ts)) :=
    .token h (.whitespace (c := ' ') rfl next)
  have y := ScanSyntax.token (g := Gap.space) (ident 'x' [] [] (p 10) rfl rfl rfl) .eof
  have eq := step (g := Gap.space) sym y
  have x := step (g := Gap.space) (ident 'x' [] " = x".toList (p 6) rfl rfl rfl) eq
  have f := step (g := Gap.space) (ident 'f' [] " x = x".toList (p 4) rfl rfl rfl) x
  exact step (g := Gap.adjacent) (ident 'l' ['e','t'] " f x = x".toList (p 0) rfl rfl rfl) f

/-- Derive the exact located AST from characters without evaluating the lexer or parser. -/
private theorem identity_file :
    parseFileNamed "f.lem" "let f x = x" = .ok ⟨"f.lem","let f x = x",[functionF]⟩ := by
  have fn : NameSyntax tokens 1 ⟨span 4 5,"f"⟩ 2 := .plain ⟨.space,rfl⟩
  have x : NameSyntax tokens 2 ⟨span 6 7,"x"⟩ 3 := .plain ⟨.space,rfl⟩
  have y : NameSyntax tokens 4 ⟨span 10 11,"x"⟩ 5 := .plain ⟨.space,rfl⟩
  have hp : PatternSyntax tokens .atom 2 paramX 3 := .id ⟨_,x,.nil⟩ x.covers
  have stop : ExprEnd tokens 5 := .eof ⟨.adjacent,rfl⟩
  have he : ExprSyntax tokens .full 4 bodyX 5 :=
    .op (.app (.app (.field (.ident ⟨_,y,.nil⟩ y.covers (Delimited.exclude stop.1 (by decide))))))
  have hh : HeadSyntax tokens false 1 (.function ⟨span 4 5,"f"⟩ [paramX]) 3 :=
    .function fn (by simp) (.cons rfl hp .nil)
  have hv : ValueSyntax tokens 0 (.plain .all ⟨_,none,bodyX⟩) 5 :=
    .plain ⟨span 0 3,.adjacent,rfl⟩ .all (.bind hh .none ⟨span 8 9,.space,rfl⟩ he)
  have hc : Covers tokens 0 5 (span 0 11) := ⟨by decide,.sym "let",.name "x",span 0 3,span 10 11,
    ⟨.adjacent,rfl⟩,⟨.space,rfl⟩,by simp,by simp,rfl⟩
  have item : ProgramItem tokens 0 functionF 5 := .value hv ⟨hc,.inl rfl⟩
  exact parseFileNamed_source_iff.mpr ⟨rfl,rfl,by simp,tokens,identity_tokens,.cons rfl item .nil⟩

run_elab do
  for name in [``Lexer.tokenize_stream, ``Lexer.tokenize_error, ``Lexer.Slice.extract,
      ``Lexer.tokenize_iff, ``Lexer.ScanSyntax.total, ``Lexer.ScanSyntax.unique, ``Lexer.ScanSyntax.lexeme,
      ``Lexer.Lexical.ident, ``Lexer.Lexical.numeric, ``Lexer.Slice.unique,
      ``Lexer.ScanSyntax.error_slice, ``Lexer.Slice.scalars, ``Lexer.byteSize_bounds, ``Lexer.Run.longest,
      ``parseFileNamed_source_iff, ``parseFileNamed_decl_slice, ``parseFileNamed_lex_error,
      ``parseFileNamed_rejected_iff, ``Covers.slice,
      ``chainRight_sound, ``chainRight_complete, ``length_source_iff, ``length_whole_iff,
      ``many_series, ``name_sound, ``path_sound, ``ty_sound, ``Covers.bounds,
      ``Reads.unique, ``many_complete, ``name_complete, ``path_complete, ``typeP_complete, ``ty_whole_iff,
      ``file_modules, ``parseFileNamed_output, ``parseFileNamed_modules, ``Series.modules_ordered,
      ``Lexer.readStringBytes?_iff, ``Lexer.Stream.string_bytes, ``string_literal,
      ``PatternSyntax.covers, ``pat_sound, ``atomicPats_sound, ``binding_sound,
      ``patternP_complete, ``pat_whole_iff, ``atomicPats_complete, ``binding_complete,
      ``infix_tiers, ``ExprSyntax.covers, ``expr_sound, ``fieldArgs_sound, ``binding_expr_sound,
      ``exprP_complete, ``fieldArgs_complete, ``expr_whole_iff, ``binding_expr_iff,
      ``typeDef_iff, ``TypeDefSyntax.covers,
      ``quantification_sound, ``scheme_iff, ``SchemeSyntax.covers, ``instanceArg_iff,
      ``RelationSyntax.covers, ``RuleSyntax.covers, ``RelationSyntax.unique, ``RuleSyntax.unique,
      ``directive_iff, ``DirectiveSyntax.covers,
      ``targets_sound, ``targets_complete, ``ValueSyntax.covers, ``Series.program_ordered,
      ``file_sound, ``parseFileNamed_grammar, ``parseFileNamed_iff, ``parseFileNamed_error_iff,
      ``file_program, ``file_program_complete, ``parseFileNamed_complete, ``parseFileNamed_program_iff,
      ``parseFileNamed_modules_iff, ``identity_file, ``nested] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on unapproved axiom {ax}"

end Silmaril.Proofs.Logic.Lem.Surface.Parser.Examples
