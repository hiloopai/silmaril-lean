module

public import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Linked
public import Silmaril.Logic.Lem.Recursion.Nominal.Predicate.Constructors

/-! # A simultaneous equation at a public constructor of each sort -/

public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Mutual
open Core Elaboration
open Datatype.Adapter (scheme UniqueAt Governed declaredIn)

variable {a : Family} {v : World} {i : a.Id} {c : a.G.Tag i}

private theorem injectAt {D : TypeModel} (same : v.types = D) (h : a.G.Realizes D)
    (z : v.frag.Const (scheme a.G i c)) {h' : a.G.Realizes v.types}
    (inj : ∀ δ xs, letI := v.types; Curried.uncurry δ _ _ (v.runtime _ z δ) xs = h'.make Fin.elim0 δ i c xs) :
    ∀ δ xs, letI := D; Curried.uncurry δ _ _ (v.runtimeAt same _ z δ) xs = h.make Fin.elim0 δ i c xs := by
  subst D
  exact inj

variable {P : Datatype.Adapter.Prepared} {r : Elaboration.Rules} {fs : List Surface.File}
  {b : DevelopmentWith r P.types fs} {k : Elaboration.Key} {site : Site b k} {ds : List Surface.TypeDef}

/-- All recursive symbols and the constructor are looked up in the
client. The right side evaluates the residual in its declaring
world, using precisely the public recursive calls on the fields. -/
theorem Linked.public_row (l : Linked site P)
    (src : InSources fs l.layout.family.subject.path (.types ds))
    (names : (Datatype.Source.inductives ds).map (·.name.val) = l.layout.family.subject.names)
    (unique : UniqueAt P l.layout.family.subject.schema) (ownsTypes : Governed P r ds)
    (i : l.layout.family.Id) (c : l.layout.family.G.Tag i) :
    letI := l.before.types
    let a := l.layout.family
    let M := b.world.runtimeAt l.exports.same
    ∃ name, (a.G.body i).constructorName c = some name ∧
      ∃ z : b.world.frag.Const (scheme a.G i c),
        b.world.lookup (a.subject.path ++ [name]) = some ⟨_, z⟩ ∧
        ∀ δ xs vs, let f := table δ M l.exports.symbol
          f i (Curried.uncurry δ _ _ (M _ z δ) xs) vs =
            (l.layout.code l.terms i c).eval δ l.before.runtime xs vs
              (fun j r => r.value δ Collect.standard f (xs j)) := by
  obtain ⟨x, hx⟩ := Predicate.Subject.named (l.imports i) c
  obtain ⟨z, key, inj⟩ := ((declaredIn b ownsTypes src).regular names unique).choose_spec i c x hx
  exact ⟨x, hx, z, key, fun δ xs vs => (congrArg (fun t => table δ (b.world.runtimeAt l.exports.same) l.exports.symbol i t vs)
    (injectAt l.exports.same l.realization z inj δ xs)).trans (l.exports.equations δ i c xs vs)⟩

end Silmaril.Logic.Lem.Recursion.Nominal.Mutual
