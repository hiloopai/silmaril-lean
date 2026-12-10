module

import Silmaril.Logic.Lem.Surface.Parser.Program.Thms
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

/-- Compute only the lexer. Derive the exact parse, including the
individual source spans and the function head, from the grammar. -/
private theorem identity_file :
    parseFileNamed "f.lem" "let f x = x" = .ok ⟨"f.lem","let f x = x",[functionF]⟩ := by
  have hl : Lexer.tokenize "f.lem" "let f x = x" = .ok tokens := by cbv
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
  exact parseFileNamed_complete hl (.cons rfl item .nil) (by simp)

run_elab do
  for name in [``Lexer.tokenize_stream, ``Lexer.tokenize_error, ``Lexer.Slice.extract,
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
