module

meta import Lean.Elab.Tactic.Cbv
import all Silmaril.Languages.Rust.Frontend.Macro
import all Silmaril.Languages.Rust.Grammar.MacroInvocation
import all Silmaril.Languages.Rust.Grammar.SimplePath
import all Silmaril.Languages.Rust.Token.Group
import all Silmaril.Languages.Rust.Token.Lex
meta import Silmaril.Languages.Rust.Frontend.Macro
meta import Silmaril.Languages.Rust.Grammar.SimplePath
meta import Silmaril.Languages.Rust.Source.Defs
meta import Silmaril.Languages.Rust.Token.Defs

/-! # Exact Rust macro invocation parses and diagnostics from source text -/

namespace Silmaril.Languages.Rust.Frontend

-- UTF-8 byte spans include the leading comment and the Unicode string content.
-- `$`, `=>`, and adjacent commas retain their original token spacing.
example : parseMacroInvocation "/*é*/ ::dep /*gap*/ ::r#gen ! [$(x => {\"é\"}),,/** doc */]  " =
    .ok ⟨⟨7, 59⟩,
      ⟨⟨7, 28⟩, some ⟨7, 9⟩, ⟨⟨9, 12⟩, "dep"⟩, [⟨⟨21, 23⟩, ⟨⟨23, 28⟩, "r#gen"⟩⟩]⟩,
      ⟨29, 30⟩, ⟨.bracket, ⟨31, 32⟩, ⟨58, 59⟩,
        [.leaf ⟨32, 33⟩ (.punct '$' .alone),
         .group .paren ⟨33, 34⟩ ⟨45, 46⟩
           [.leaf ⟨34, 35⟩ (.word "x"), .leaf ⟨36, 37⟩ (.punct '=' .joint),
            .leaf ⟨37, 38⟩ (.punct '>' .alone),
            .group .brace ⟨39, 40⟩ ⟨44, 45⟩ [.leaf ⟨40, 44⟩ (.literal .string "\"é\"")]],
         .leaf ⟨46, 47⟩ (.punct ',' .joint), .leaf ⟨47, 48⟩ (.punct ',' .alone),
         .leaf ⟨48, 58⟩ (.punct '#' .alone),
         .group .bracket ⟨48, 58⟩ ⟨48, 58⟩
           [.leaf ⟨48, 58⟩ (.word "doc"), .leaf ⟨48, 58⟩ (.punct '=' .alone),
            .leaf ⟨48, 58⟩ (.literal .string "\" doc \"")]]⟩⟩ := by cbv

example : parseMacroInvocation "crate::m /*t*/ ! (2)" = .ok
    ⟨⟨0, 20⟩, ⟨⟨0, 8⟩, none, ⟨⟨0, 5⟩, "crate"⟩, [⟨⟨5, 7⟩, ⟨⟨7, 8⟩, "m"⟩⟩]⟩,
      ⟨15, 16⟩, ⟨.paren, ⟨17, 18⟩, ⟨19, 20⟩, [.leaf ⟨18, 19⟩ (.decimal "2")]⟩⟩ := by cbv

#guard match parseMacroInvocation "/*é*/ λ::r#東京!({é r#é})" with
  | .ok ⟨⟨7, 32⟩,
      ⟨⟨7, 19⟩, none, ⟨⟨7, 9⟩, "λ"⟩, [⟨⟨9, 11⟩, ⟨⟨11, 19⟩, "r#東京"⟩⟩]⟩,
      ⟨19, 20⟩, ⟨.paren, ⟨20, 21⟩, ⟨31, 32⟩,
        [.group .brace ⟨21, 22⟩ ⟨30, 31⟩
          [.leaf ⟨22, 25⟩ (.word "é"), .leaf ⟨26, 30⟩ (.word "r#é")]]⟩⟩ => true
  | _ => false

private def macroPrefix (source : String) : Except Diagnostic (MacroInvocation × List TokenTree) := do
  let stream ← (lex source).bind group
  parseMacroInvocationPrefix stream.eofByte stream.trees

-- The apparent invocation in the body stays a sequence of token trees.
-- A semicolon and the following invocation remain available to the caller.
example : macroPrefix "super::r#gen ! {m![()]} ; next![]" = .ok
    (⟨⟨0, 23⟩, ⟨⟨0, 12⟩, none, ⟨⟨0, 5⟩, "super"⟩, [⟨⟨5, 7⟩, ⟨⟨7, 12⟩, "r#gen"⟩⟩]⟩,
       ⟨13, 14⟩, ⟨.brace, ⟨15, 16⟩, ⟨22, 23⟩,
         [.leaf ⟨16, 17⟩ (.word "m"), .leaf ⟨17, 18⟩ (.punct '!' .alone),
          .group .bracket ⟨18, 19⟩ ⟨21, 22⟩ [.group .paren ⟨19, 20⟩ ⟨20, 21⟩ []]]⟩⟩,
     [.leaf ⟨24, 25⟩ (.punct ';' .alone), .leaf ⟨26, 30⟩ (.word "next"),
      .leaf ⟨30, 31⟩ (.punct '!' .alone), .group .bracket ⟨31, 32⟩ ⟨32, 33⟩ []]) := by cbv

example : macroPrefix "self::sub::m!();" = .ok
    (⟨⟨0, 15⟩, ⟨⟨0, 12⟩, none, ⟨⟨0, 4⟩, "self"⟩,
       [⟨⟨4, 6⟩, ⟨⟨6, 9⟩, "sub"⟩⟩, ⟨⟨9, 11⟩, ⟨⟨11, 12⟩, "m"⟩⟩]⟩,
       ⟨12, 13⟩, ⟨.paren, ⟨13, 14⟩, ⟨14, 15⟩, []⟩⟩,
     [.leaf ⟨15, 16⟩ (.punct ';' .alone)]) := by cbv

private def issue (source : String) : Option (Phase × ErrorCode × Span) :=
  match parseMacroInvocation source with
  | .ok _ => none
  | .error d => some (d.phase, d.code, d.span)

example : issue "m()" = some (.parse, .expected, ⟨1, 3⟩) := by cbv
example : issue "m! /*é*/" = some (.parse, .expected, ⟨9, 9⟩) := by cbv
example : issue "m!x" = some (.parse, .expected, ⟨2, 3⟩) := by cbv
example : issue "m!=()" = some (.parse, .expected, ⟨1, 3⟩) := by cbv
example : issue "m!!()" = some (.parse, .expected, ⟨2, 3⟩) := by cbv
example : issue "m! /** d */ ()" = some (.parse, .expected, ⟨3, 11⟩) := by cbv
example : issue "m!([)]" = some (.group, .mismatchedClose, ⟨4, 5⟩) := by cbv
example : issue "m!(" = some (.group, .unclosedGroup, ⟨3, 3⟩) := by cbv

example : issue ": :m!()" = some (.parse, .expected, ⟨0, 1⟩) := by cbv
example : issue "m: :n!()" = some (.parse, .expected, ⟨1, 2⟩) := by cbv
example : issue "m:/**/:n!()" = some (.parse, .expected, ⟨1, 2⟩) := by cbv
example : issue "m:: /*é*/" = some (.parse, .expected, ⟨10, 10⟩) := by cbv
example : issue "m:::n!()" = some (.parse, .expected, ⟨3, 4⟩) := by cbv
example : issue "m::<T>!()" = some (.parse, .expected, ⟨3, 4⟩) := by cbv
example : issue "gen!()" = some (.parse, .expected, ⟨0, 3⟩) := by cbv
example : issue "Self::m!()" = some (.parse, .expected, ⟨0, 4⟩) := by cbv
example : issue "r#self!()" = some (.lex, .invalidLexeme, ⟨0, 6⟩) := by cbv
example : issue "$crate::m!()" = some (.parse, .expected, ⟨0, 1⟩) := by cbv

example : issue "m!();" = some (.parse, .trailingInput, ⟨4, 5⟩) := by cbv
example : issue "m![];" = some (.parse, .trailingInput, ⟨4, 5⟩) := by cbv
example : issue "m!{};" = some (.parse, .trailingInput, ⟨4, 5⟩) := by cbv
example : issue "m!{} next!()" = some (.parse, .trailingInput, ⟨5, 9⟩) := by cbv
example : issue "macro_rules! m {}" = some (.parse, .expected, ⟨13, 14⟩) := by cbv

end Silmaril.Languages.Rust.Frontend
