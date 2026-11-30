module

meta import Lean.Elab.Tactic.Cbv
import all Silmaril.Languages.Rust.Frontend.Defs
import all Silmaril.Languages.Rust.Grammar.Defs
import all Silmaril.Languages.Rust.Grammar.Parser
import Silmaril.Languages.Rust.Syntax.Fixtures
import all Silmaril.Languages.Rust.Token.Group
import all Silmaril.Languages.Rust.Token.Lex

/-! Kernel-checked reductions from source strings to ASTs and diagnostics.
`cbv` uses the scanner's recursion equations to reduce concrete inputs. -/

namespace Silmaril.Languages.Rust.Frontend

example : parseExpr "&x" = .ok Fixtures.sharedBorrow := by cbv
example : parseExpr "&mut *p" = .ok Fixtures.mutableBorrow := by cbv
example : parseExpr "*p" = .ok Fixtures.readDeref := by cbv
example : parseExpr "*p = y" = .ok Fixtures.assignDeref := by cbv

example : parseExpr "{ let mut x = 0; let p = &mut x; *p = 1; *p }" =
    .ok (.block Fixtures.borrowWriteRead) := by cbv

example : parseExpr "{ id(x); }" = .ok (.block Fixtures.callStatement) := by cbv
example : parseExpr "{ id(x) }" = .ok (.block Fixtures.callTail) := by cbv
example : parseExpr "{ ; () }" =
    .ok (.block ⟨⟨0, 8⟩, [.empty ⟨2, 3⟩], some (.unit ⟨4, 6⟩)⟩) := by cbv

private def identitySource := "fn id<T>(x: T) -> T { x }"

example : parseFile identitySource = .ok ⟨⟨0, 25⟩, [Fixtures.genericIdentity]⟩ := by cbv
example : parseExpr "(id::<T>)(x,)" = .ok Fixtures.explicitInstantiation := by cbv

example :
    (match parseFile (identitySource ++ "\nfn use_id(x: u8) -> u8 { id::<u8>(x) }\n") with
    | .ok ⟨fileSpan, [id, useId]⟩ => some (fileSpan, id, useId.name, useId.body.tail)
    | _ => none) =
    some (⟨0, 65⟩, Fixtures.genericIdentity, ⟨⟨29, 35⟩, "use_id", false⟩,
      some (.call ⟨51, 62⟩
        (.path ⟨51, 59⟩ ⟨⟨51, 53⟩, "id", false⟩ [.path ⟨56, 58⟩ ⟨⟨56, 58⟩, "u8", false⟩ []])
        [.path ⟨60, 61⟩ ⟨⟨60, 61⟩, "x", false⟩ []])) := by cbv

-- The block and call groups survive trivia removal, and spans count UTF-8 bytes.
example : parseExpr "{ /*é/*🦀*/x*/ (id)(x) } //λ" =
    .ok (.block ⟨⟨0, 27⟩, [], some (.call ⟨18, 25⟩
      (.paren ⟨18, 22⟩ (.path ⟨19, 21⟩ ⟨⟨19, 21⟩, "id", false⟩ []))
      [.path ⟨23, 24⟩ ⟨⟨23, 24⟩, "x", false⟩ []])⟩) := by cbv

example : parseExpr "/*é*/ r#gen" = .ok (.path ⟨7, 12⟩ ⟨⟨7, 12⟩, "gen", true⟩ []) := by cbv

private def issue {α : Type} (result : Except Diagnostic α) :
    Option (Phase × ErrorCode × Span × Option Span) :=
  match result with
  | .ok _ => none
  | .error d => some (d.phase, d.code, d.span, d.relatedSpan)

-- Lexing reports its error before the unmatched delimiter reaches grouping.
example : issue (parseExpr ") /*🦀") =
    some (.lex, .unterminatedComment, ⟨2, 8⟩, none) := by cbv
example : issue (parseFile "fn r#self() {}") =
    some (.lex, .invalidLexeme, ⟨3, 9⟩, none) := by cbv

example : issue (parseExpr "/*é*/{)") =
    some (.group, .mismatchedClose, ⟨7, 8⟩, some ⟨6, 7⟩) := by cbv
example : issue (parseFile "({ //é\r\n") =
    some (.group, .unclosedGroup, ⟨9, 9⟩, some ⟨1, 2⟩) := by cbv

example : issue (parseFile "fn gen() {}") = some (.parse, .expected, ⟨3, 6⟩, none) := by cbv

-- Trivia breaks punctuation adjacency even though grouping discards it.
example : issue (parseExpr "id:/*é*/:<T>") = some (.parse, .trailingInput, ⟨2, 3⟩, none) := by cbv
example : issue (parseFile "fn f() -/*é*/> T {}") = some (.parse, .expected, ⟨7, 8⟩, none) := by cbv
example : issue (parseFile "fn f() {} tail") = some (.parse, .trailingInput, ⟨10, 14⟩, none) := by cbv

-- EOF diagnostics use the physical source end or the current group's closing byte.
example : issue (parseFile "fn f() //λ") = some (.parse, .expected, ⟨11, 11⟩, none) := by cbv
example : issue (parseExpr "{ let x = y /*é*/ }") =
    some (.parse, .expected, ⟨19, 19⟩, none) := by cbv

end Silmaril.Languages.Rust.Frontend
