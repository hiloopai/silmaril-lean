module

public import Silmaril.Languages.Rust.Grammar.LocalBlock.Defs
import Silmaril.Proofs.Languages.Rust.Grammar.LocalBlock

public section

namespace Silmaril.Languages.Rust.Grammar

/-- Exact mixed block correspondence, including braces, order, tail, budget and sibling suffix. -/
theorem parseSelectedLocalBlockPrefixWithFuel_iff {fuel eof : Nat} {trees rest : List TokenTree} {b : LocalBlock} :
    parseSelectedLocalBlockPrefixWithFuel fuel eof trees = .ok (b, rest) ↔ SelectedLocalBlockPrefix fuel trees b rest :=
  Proofs.parseSelectedLocalBlockPrefixWithFuel_iff

/-- The entire grouped slice is exactly a selected block with empty sibling suffix. -/
theorem parseSelectedLocalBlock_iff {stream : TokenStream} {block : LocalBlock} :
    parseSelectedLocalBlock stream = .ok block ↔ SelectedLocalBlockSyntax stream block :=
  Proofs.parseSelectedLocalBlock_iff

/-- Projection keeps the entire legacy sequence and tail, or fails. -/
theorem localBlock_projectLegacy_iff {block : LocalBlock} {value : Block} :
    block.projectLegacy = some value ↔
      block.entries = value.stmts.map LocalBlockEntry.legacy ∧ block.span = value.span ∧ block.tail = value.tail :=
  Proofs.localBlock_projectLegacy_iff

/-- A selected declaration head propagates the item delegate's error unchanged. -/
theorem localDeclaration_commit {fuel eof : Nat} {opening closing : Span} {children rest : List TokenTree}
    {d : Diagnostic} (head : LocalDispatchPrefix closing.startByte children .declaration)
    (malformed : parseItemPrefix closing.startByte children = .error d) :
    parseSelectedLocalBlockPrefixWithFuel (fuel + 2) eof (.group .brace opening closing children :: rest) = .error d :=
  Proofs.localDeclaration_commit head malformed

/-- A selected macro head does not retry a malformed invocation as an expression. -/
theorem localMacro_commit {fuel eof : Nat} {opening closing : Span} {children rest input : List TokenTree}
    {d : Diagnostic} {dec : ItemDecoration}
    (head : LocalDispatchPrefix closing.startByte children (.macroStatement dec input)) (visible : dec.visibility = none)
    (malformed : parseBareMacroInvocationPrefix closing.startByte input = .error d) :
    parseSelectedLocalBlockPrefixWithFuel (fuel + 2) eof (.group .brace opening closing children :: rest) = .error d :=
  Proofs.localMacro_commit head visible malformed

end Silmaril.Languages.Rust.Grammar
