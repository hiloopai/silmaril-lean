module

public import Silmaril.Logic.Lem.Recursion.Nominal.Predicate.Linked
public import Silmaril.Logic.Lem.Datatype.Adapter.Thms

/-! # Predicate equations at every public constructor of the selected sort -/

public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Predicate
open Core Elaboration
open Datatype.Adapter (scheme UniqueAt Governed declaredIn)

variable {P : Datatype.Adapter.Prepared} {fs : List Surface.File} {r : Elaboration.Rules}
  {b : DevelopmentWith r P.types fs} {k : Elaboration.Key} {ds : List Surface.TypeDef}

theorem Subject.named {a : Subject} {v : Elaboration.Frame} (h : a.imported v) (c : a.tag) :
    ∃ name, (a.group.body a.root).constructorName c = some name := by
  cases e : (a.group.body a.root).constructorName c with
  | none => have := h c; simp [Subject.key?, e] at this
  | some name => exact ⟨name, rfl⟩

/-- Identify the exported constructor and helper at the same final runtime.
The declaration group may contain additional mutually recursive sorts. -/
theorem Linked.public_row (l : Linked P b k)
    (src : InSources fs l.layout.program.subject.path (.types ds))
    (names : (Datatype.Source.inductives ds).map (·.name.val) = l.layout.program.subject.names)
    (same : UniqueAt P l.layout.program.subject.schema) (owns : Governed P r ds)
    (c : l.layout.program.subject.tag) :
    letI := b.world.types
    let p := l.layout.program
    let a := p.subject
    let u := l.exports
    ∃ name, (a.group.body a.root).constructorName c = some name ∧
      ∃ z : b.world.frag.Const (scheme a.group a.root c),
        b.world.lookup (a.path ++ [name]) = some ⟨_, z⟩ ∧
        ∀ δ xs, b.world.runtime _ u.fn δ (Curried.uncurry δ _ _ (b.world.runtime _ z δ) xs) =
          (p.clauses c).eval δ xs u.library.val.ops (u.prior.value δ) (b.world.runtime _ u.fn δ) := by
  obtain ⟨x, hx⟩ := Subject.named l.constructors c
  obtain ⟨z, key, inj⟩ := ((declaredIn b owns src).regular names same).choose_spec _ c x hx
  exact ⟨x, hx, z, key, fun δ xs => (congrArg (b.world.runtime _ l.exports.fn δ) (inj δ xs)).trans (l.exports.equations δ c xs)⟩

end Silmaril.Logic.Lem.Recursion.Nominal.Predicate
