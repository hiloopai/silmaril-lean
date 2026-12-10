module

import Silmaril.Logic.Lem.Surface.Parser.Modules.Thms
import Silmaril.Logic.Lem.Surface.Parser.Literals.Thms
import Silmaril.Logic.Lem.Surface.Parser.Expressions.Complete.Thms
import all Silmaril.Logic.Lem.Surface.Defs
import all Silmaril.Logic.Lem.Surface.Lexer.Defs
import all Silmaril.Logic.Lem.Surface.Parser.Basic
import all Silmaril.Logic.Lem.Surface.Parser.Types
import all Silmaril.Logic.Lem.Surface.Parser.Declarations
meta import Lean.Elab.Term
meta import Lean.Util.CollectAxioms

/-! # A checked whole-file example and transitive axiom audit -/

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
      ``nested] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on unapproved axiom {ax}"

end Silmaril.Proofs.Logic.Lem.Surface.Parser.Examples
