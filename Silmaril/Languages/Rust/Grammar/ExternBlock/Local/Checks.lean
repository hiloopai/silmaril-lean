module

meta import Lean.Elab.Tactic.Cbv
import all Silmaril.Languages.Rust.Grammar.ExternBlock.Parser
import Silmaril.Languages.Rust.Grammar.ExternBlock.Abi.Thms
import Silmaril.Languages.Rust.Grammar.ExternBlock.Local.Thms
import all Silmaril.Languages.Rust.Grammar.Parser
meta import Silmaril.Languages.Rust.Grammar.Parser

/-! # Local extern step, budget and sibling checks -/

namespace Silmaril.Languages.Rust.Grammar

open Parser

private def externTokens : List TokenTree :=
  [.leaf ⟨1, 7⟩ (.word "unsafe"), .leaf ⟨8, 14⟩ (.word "extern"),
    .group .brace ⟨15, 16⟩ ⟨16, 17⟩ []]

private def externBody : ExternBlock :=
  ⟨⟨1, 17⟩, ⟨1, 7⟩, ⟨8, 14⟩, none, ⟨15, 16⟩, ⟨16, 17⟩, [], []⟩

private theorem written (fuel eof : Nat) (rest : List TokenTree) :
    LocalExternStmtPrefix eof (fuel + 1) (externTokens ++ rest) (.externBlock [] externBody) rest := by
  apply LocalExternStmtPrefix.externBlock (.bare (by simp [externTokens]))
  exact .block .omitted supportsForeignVariadicAbi_iff (.stop (by simp)) .nil

example (fuel eof : Nat) (rest : List TokenTree) :
    localExternStmtPrefix (fuel + 1) eof (externTokens ++ rest) =
      .ok (some (.externBlock [] externBody, rest)) :=
  localExternStmtPrefix_iff.mpr (written fuel eof rest)

example (eof : Nat) (rest : List TokenTree) :
    ¬ LocalExternStmtPrefix eof 0 (externTokens ++ rest) (.externBlock [] externBody) rest := by
  intro impossible
  cases impossible

example (eof : Nat) (rest : List TokenTree) :
    localExternStmtPrefix 0 eof (externTokens ++ rest) =
      .error ⟨.parse, .unsupported, ⟨1, 7⟩, none, "parser recursion budget exhausted"⟩ := rfl

private def unitTail : List TokenTree := [.group .paren ⟨18, 19⟩ ⟨19, 20⟩ []]

example (eof : Nat) (outerSiblings : List TokenTree) :
    blockPrefixWithFuel 6 eof
      (.group .brace ⟨0, 1⟩ ⟨20, 21⟩ (externTokens ++ unitTail) :: outerSiblings) =
      .ok (.mk ⟨0, 21⟩ [.externBlock [] externBody] (some (.unit ⟨18, 20⟩)), outerSiblings) :=
  blockPrefixWithFuel_of_localExtern (written 4 20 unitTail) (by cbv)

example (eof : Nat) (outerSiblings : List TokenTree) :
    blockPrefixWithFuel 2 eof (.group .brace ⟨0, 1⟩ ⟨18, 19⟩ externTokens :: outerSiblings) =
      .error ⟨.parse, .unsupported, ⟨18, 18⟩, none, "parser recursion budget exhausted"⟩ := by cbv

example : localExternStmtPrefix 1 22
    (.leaf ⟨0, 3⟩ (.word "pub") :: externTokens) = .ok none := by cbv

/-- info: 'Silmaril.Languages.Rust.Grammar.localExternStmtPrefix_iff' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms localExternStmtPrefix_iff

/-- info: 'Silmaril.Languages.Rust.Grammar.blockPrefixWithFuel_of_localExtern' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms blockPrefixWithFuel_of_localExtern

end Silmaril.Languages.Rust.Grammar
