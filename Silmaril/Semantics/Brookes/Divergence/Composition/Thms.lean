module

public import Silmaril.Semantics.Brookes.Divergence.Composition.Defs
public import Silmaril.Semantics.Brookes.Divergence.Thms
import Silmaril.Proofs.Semantics.Brookes.Divergence.Composition

public section

namespace Silmaril.Semantics.Brookes.Divergence

universe u v w x y

variable {Store : Type u} {A : Type v} {B : Type w} {X : Type x}

theorem Machine.completed_returning (a : A) :
    (Machine.returning (Store := Store) a).completed () = Behavior.ret a :=
  Proofs.Semantics.Brookes.Divergence.Composition.completed_returning a

/-- Combining the controls of a machine family preserves its finite behaviors. -/
theorem Machine.completed_indexed {Y : A → Type y} (family : (a : A) → Machine Store (Y a) B)
    (a : A) (x : Y a) : (Machine.indexed family).completed ⟨a, x⟩ = (family a).completed x :=
  Proofs.Semantics.Brookes.Divergence.Composition.completed_indexed family a x

/-- Finite projection sends a silent continuation dispatch to Brookes bind. -/
theorem Machine.completed_bind {Y : Type y} (first : Machine Store X A) (next : Machine Store Y B)
    (entry : A → Y) (x : X) :
    (first.bind next entry).completed (.inl x) =
      (first.completed x).bind (fun a => next.completed (entry a)) :=
  Proofs.Semantics.Brookes.Divergence.Composition.completed_bind first next entry x

/-- Finite projection of feedback is the least Brookes iterator. -/
theorem Machine.completed_feedback {Y : A → Type y}
    (body : (a : A) → Machine Store (Y a) (B ⊕ A)) (entry : (a : A) → Y a) (a : A) :
    (Machine.feedback body entry).completed ⟨a, entry a⟩ =
      Behavior.iterate (fun a => (body a).completed (entry a)) a :=
  Proofs.Semantics.Brookes.Divergence.Composition.completed_feedback body entry a

/-- Every complete open word and result agrees with the finite iterator on
the completed seed and body machines. -/
theorem Machine.completed_iterateMachines {Y : A → Type y} (seed : Machine Store X A)
    (body : (a : A) → Machine Store (Y a) (B ⊕ A)) (entry : (a : A) → Y a) (x : X) :
    (seed.iterateMachines body entry).completed (.inl x) =
      (seed.completed x).bind (Behavior.iterate fun a => (body a).completed (entry a)) :=
  Proofs.Semantics.Brookes.Divergence.Composition.completed_iterateMachines seed body entry x

theorem Machine.bind_steps_left_iff {Y : Type y} {first : Machine Store X A}
    {next : Machine Store Y B} {entry : A → Y} {x x' : X} {label : Label Store} :
    (first.bind next entry).Steps (.inl x) label (.inl x') ↔ first.Steps x label x' :=
  Proofs.Semantics.Brookes.Divergence.Composition.bind_steps_left_iff

theorem Machine.bind_steps_right {Y : Type y} {first : Machine Store X A}
    {next : Machine Store Y B} {entry : A → Y} {y y' : Y} {label : Label Store}
    (h : next.Steps y label y') :
    (first.bind next entry).Steps (.inr y) label (.inr y') :=
  Proofs.Semantics.Brookes.Divergence.Composition.bind_steps_right h

theorem Machine.feedback_steps_body {Y : A → Type y}
    {body : (a : A) → Machine Store (Y a) (B ⊕ A)} {entry : (a : A) → Y a}
    {a : A} {x x' : Y a} {label : Label Store} (h : (body a).Steps x label x') :
    (Machine.feedback body entry).Steps ⟨a, x⟩ label ⟨a, x'⟩ :=
  Proofs.Semantics.Brookes.Divergence.Composition.feedback_steps_body h

theorem Machine.InfiniteRun.prefix_mapControl {Y : Type y} {part : Machine Store X A}
    {host : Machine Store Y B} {x : X} {initial : Store} (run : part.InfiniteRun x initial)
    (embed : X → Y)
    (step : ∀ ⦃x label next⦄, part.Steps x label next → host.Steps (embed x) label (embed next))
    (n : Nat) : (run.mapControl embed step).prefix n = run.prefix n :=
  Proofs.Semantics.Brookes.Divergence.Composition.prefix_mapControl run embed step n

end Silmaril.Semantics.Brookes.Divergence
