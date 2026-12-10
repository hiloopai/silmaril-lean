module

public import Silmaril.Logic.Lem.Elaboration.Scope.Defs

/-! # Lexical pattern binders in scope order -/

@[expose] public section
namespace Silmaril.Logic.Lem.Pattern.Linker
open Elaboration

/-- Discover names for the lexical pass, last binder first. The installation
pass compares the entire publication with the typed pattern scope. -/
def names (ns : Namespace) (pat : Surface.Pattern) : List String :=
  match pat with
  | ⟨_, .wild⟩ | ⟨_, .lit _⟩ => []
  | ⟨_, .alias p x⟩ => x.val :: names ns p
  | ⟨_, .typed p _⟩ | ⟨_, .paren p⟩ => names ns p
  | ⟨_, .add x _⟩ => [x.val]
  | ⟨_, .app id []⟩ =>
    if id.rest.isEmpty && (ns.constructorAt (components id)).isNone then [id.root.val] else []
  | ⟨_, .app _ ps⟩ | ⟨_, .tuple ps⟩ | ⟨_, .list ps⟩ | ⟨_, .vector ps⟩ | ⟨_, .vectorConcat ps⟩ =>
    (ps.map (names ns)).reverse.flatten
  | ⟨_, .cons h t⟩ => names ns t ++ names ns h
  | ⟨_, .record fields⟩ => (fields.map fun f => names ns f.2).reverse.flatten
termination_by sizeOf pat
decreasing_by
  all_goals first
    | decreasing_tactic
    | have := List.sizeOf_lt_of_mem ‹f ∈ fields›; cases f; simp_all; omega

end Silmaril.Logic.Lem.Pattern.Linker
