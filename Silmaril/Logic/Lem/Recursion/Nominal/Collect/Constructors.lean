module

public import Silmaril.Logic.Lem.Recursion.Nominal.Collect.Linked
public import Silmaril.Logic.Lem.Datatype.Adapter.Thms

/-! # Equations at the public constructor names -/

public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Collect
open Core Elaboration
open Datatype.Adapter (scheme UniqueAt Governed declaredIn)

variable {P : Datatype.Adapter.Prepared} {fs : List Surface.File} {r : Elaboration.Rules}
  {b : DevelopmentWith r P.types fs} {k : Elaboration.Key} {ds : List Surface.TypeDef}

/-- From the source occurrence and inversion for its type group, replace
each semantic injection by the public curried constructor in the final world. -/
theorem Linked.public_row (l : Linked P b k)
    (src : InSources fs l.layout.program.variant.path (.types ds))
    (names : (Datatype.Source.inductives ds).map (·.name.val) = [l.layout.program.variant.name])
    (same : UniqueAt P l.layout.program.variant.schema) (owns : Governed P r ds)
    (c : l.layout.program.variant.tag) :
    letI := b.world.types
    let p := l.layout.program
    let a := p.variant
    let u := l.exports
    ∃ z : b.world.frag.Const (scheme a.group Variant.root c),
      b.world.lookup (a.path ++ [a.names.get c]) = some ⟨_, z⟩ ∧
      ∀ δ xs, b.world.runtime _ u.fn δ (Curried.uncurry δ _ _ (b.world.runtime _ z δ) xs) =
        (p.clauses c).eval δ xs u.library.val.ops (b.world.runtime _ u.fn δ) := by
  obtain ⟨_, all⟩ := (declaredIn b owns src).regular names same
  obtain ⟨z, found, make⟩ := all Variant.root c _ rfl
  exact ⟨z, found, fun δ xs => (congrArg (b.world.runtime _ l.exports.fn δ) (make δ xs)).trans (l.exports.equations δ c xs)⟩

end Silmaril.Logic.Lem.Recursion.Nominal.Collect
