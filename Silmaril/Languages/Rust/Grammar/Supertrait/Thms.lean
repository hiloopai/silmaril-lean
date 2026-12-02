module

public import Silmaril.Languages.Rust.Grammar.Supertrait.Defs
import Silmaril.Proofs.Languages.Rust.Grammar.Supertrait

namespace Silmaril.Languages.Rust.Grammar

/-- Exact header, bounds, associated members, and sibling suffix. -/
public theorem parseSupertraitPrefix_iff {eof : Nat} {trees rest : List TokenTree}
    {item : Decorated SupertraitItem} :
    parseSupertraitPrefix eof trees = .ok (item, rest) ↔ SupertraitPrefix eof trees item rest :=
  Proofs.parseSupertraitPrefix_iff

/-- Whole grouped input is exactly a selected trait with an empty suffix. -/
public theorem parseSupertraitTrees_iff {eof : Nat} {trees : List TokenTree} {item : Decorated SupertraitItem} :
    parseSupertraitTrees eof trees = .ok item ↔ SupertraitPrefix eof trees item [] :=
  Proofs.parseSupertraitTrees_iff

end Silmaril.Languages.Rust.Grammar
