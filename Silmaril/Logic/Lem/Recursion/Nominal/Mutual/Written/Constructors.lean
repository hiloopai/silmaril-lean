module

public import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Written.Linked
public import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Constructors

/-! # Original recursive equations on public constructors in the final runtime -/

public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Written
open Core Elaboration
open Datatype.Adapter (scheme UniqueAt Governed)
variable {P : Datatype.Adapter.Prepared} {r : Elaboration.Rules} {fs : List Surface.File}
  {b : DevelopmentWith r P.types fs} {k : Elaboration.Key} {site : Mutual.Site b k} {ds : List Surface.TypeDef}

/-- Use the constructor and recursive functions visible to a client.
The RHS keeps the lexical scope of the original declaration. -/
theorem Solution.public_row (u : Solution site P)
    (src : InSources fs u.group.layout.family.subject.path (.types ds))
    (names : (Datatype.Source.inductives ds).map (·.name.val) = u.group.layout.family.subject.names)
    (unique : UniqueAt P u.group.layout.family.subject.schema) (ownsTypes : Governed P r ds)
    (i : u.group.layout.family.Id) (c : u.group.layout.family.G.Tag i) :
    letI := u.group.before.types
    let a := u.group.layout.family
    let M := b.world.runtimeAt u.group.exports.same
    ∃ name, (a.G.body i).constructorName c = some name ∧
      ∃ z : b.world.frag.Const (scheme a.G i c),
        b.world.lookup (a.subject.path ++ [name]) = some ⟨_, z⟩ ∧
        ∀ δ xs vs, let f := table δ M u.group.exports.symbol
          f i (Curried.uncurry δ _ _ (M _ z δ) xs) vs =
            u.source.trees.rhs u.group.before.runtime δ (u.source.meaning δ) u.group.realization f i c xs vs := by
  obtain ⟨n, key, z, hit, law⟩ := u.group.public_row src names unique ownsTypes i c
  exact ⟨n, key, z, hit, fun δ xs vs =>
    (law δ xs vs).trans (u.source.evaluate u.group.realization δ _ i c xs vs).symm⟩

end Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Written
