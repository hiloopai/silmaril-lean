module

public import Silmaril.Languages.Rust.Grammar.ExternBlock.Lifetime.Parser
public import Silmaril.Languages.Rust.Grammar.ItemSequence
import Silmaril.Proofs.Languages.Rust.Grammar.ExternBlock.Lifetime

public section

namespace Silmaril.Languages.Rust.Grammar

/-- The angle clause's exact result and suffix, delegating only the outer
attribute prefix of each binder to the shared parser. -/
theorem parseForeignLifetimeParamsPrefix_iff {eofByte : Nat} {trees rest : List TokenTree}
    {params : Option ForeignLifetimeParams} :
    parseForeignLifetimeParamsPrefix eofByte trees = .ok (params, rest) ↔
      ForeignLifetimeParamsPrefix (fun eof trees attrs suffix =>
        ItemSequence.parseOuterAttrs eof trees = .ok (attrs, suffix)) eofByte trees params rest :=
  Proofs.Languages.Rust.Grammar.parseForeignLifetimeParamsPrefix_iff

/-- The exact lifetime predicate list leaves the semicolon and every sibling
after it. The success correspondence has no attribute or type delegate. -/
theorem parseForeignLifetimeWherePrefix_iff {eofByte : Nat} {trees rest : List TokenTree}
    {predicates : Option ForeignLifetimeWhere} :
    parseForeignLifetimeWherePrefix eofByte trees = .ok (predicates, rest) ↔
      ForeignLifetimeWherePrefix trees predicates rest :=
  Proofs.Languages.Rust.Grammar.parseForeignLifetimeWherePrefix_iff

end Silmaril.Languages.Rust.Grammar
