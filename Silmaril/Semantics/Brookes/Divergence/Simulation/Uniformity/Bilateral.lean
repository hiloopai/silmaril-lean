module

public import Silmaril.Semantics.Brookes.Divergence.Simulation.Uniformity.Thms
public import Silmaril.Semantics.Brookes.Divergence.Context.Defs
import Silmaril.Proofs.Semantics.Brookes.Divergence.Simulation.Uniformity.Bilateral

public section

namespace Silmaril.Semantics.Brookes.Divergence

universe u v w o x y z d r k e

namespace Machine.Bilateral

variable {Store : Type u} {A : Type v} {B : Type w} {C : Type o}
  {X : Type x} {Y : Type y} {Z : Type z}
  {p : Machine Store X A} {q : Machine Store Y A} {m : Machine Store Z A}
  {a : X} {b : Y} {c : Z}

@[expose] def refl (p : Machine Store X A) (x : X) : Machine.Bilateral.{u,v,x,x,r} p x p x :=
  ⟨.refl p, .refl p, ⟨PUnit.unit, rfl⟩, ⟨PUnit.unit, rfl⟩⟩

@[expose] def symm (cmp : Machine.Bilateral.{u,v,x,y,r} p a q b) :
    Machine.Bilateral.{u,v,y,x,r} q b p a :=
  ⟨cmp.backward, cmp.forward, cmp.backwardEntry, cmp.forwardEntry⟩

@[expose] def trans (first : Machine.Bilateral.{u,v,x,y,r} p a q b)
    (next : Machine.Bilateral.{u,v,y,z,k} q b m c) :
    Machine.Bilateral.{u,v,x,z,max r k} p a m c where
  forward := first.forward.trans next.forward
  backward := next.backward.trans first.backward
  forwardEntry := by
    obtain ⟨r, hr⟩ := first.forwardEntry
    obtain ⟨s, hs⟩ := next.forwardEntry
    exact ⟨(s, r), b, hr, hs⟩
  backwardEntry := by
    obtain ⟨r, hr⟩ := next.backwardEntry
    obtain ⟨s, hs⟩ := first.backwardEntry
    exact ⟨(s, r), b, hr, hs⟩

/-- The original state and its image stay related at seed and feedback
entries. The square compares identical exit values and mapped continue
values, by weak simulation in both directions. -/
@[expose] def iterateMap {SeedX : Type z} {SeedY : Type d}
    {L : A → Type x} {M : B → Type y} {f : A → B}
    {seed : Machine Store SeedX A} {seed' : Machine Store SeedY B}
    {a : SeedX} {b : SeedY}
    {body : (a : A) → Machine Store (L a) (C ⊕ A)}
    {body' : (b : B) → Machine Store (M b) (C ⊕ B)}
    {enter : ∀ a, L a} {enter' : ∀ b, M b}
    (seedSquare : Machine.Bilateral.{u,w,z,d,k} (seed.mapReturn f) a seed' b)
    (bodySquare : ∀ a, Machine.Bilateral.{u,max o w,x,y,r}
      ((body a).mapReturn (Sum.map id f)) (enter a) (body' (f a)) (enter' (f a))) :
    Machine.Bilateral.{u,o,max z v x,max d w y,max k v r}
      (seed.iterateMachines body enter) (.inl a) (seed'.iterateMachines body' enter') (.inl b) where
  forward := Machine.RelSimulation.iterateMachines (l := id) (m := f)
    (seedSquare.forward.relMapForward.mono (fun a _ eq => ⟨a, rfl, eq⟩))
    (fun a => (bodySquare a).forward.relMapForward.mono (by
      intro s t h
      subst t
      cases s with
      | inl c => exact .exit c
      | inr b => exact .again ⟨b, rfl, rfl⟩))
    enter enter' (fun a => (bodySquare a).forwardEntry)
  backward := Machine.RelSimulation.iterateMachines (l := f) (m := id)
    (seedSquare.backward.relMapBackward.mono (fun _ a eq => ⟨a, eq, rfl⟩))
    (fun a => (bodySquare a).backward.relMapBackward.mono (by
      intro s t h
      subst s
      cases t with
      | inl c => exact .exit c
      | inr b => exact .again ⟨b, rfl, rfl⟩))
    enter' enter (fun a => (bodySquare a).backwardEntry)
  forwardEntry := by
    obtain ⟨rank, h⟩ := seedSquare.forwardEntry
    exact ⟨.inl rank, .first h⟩
  backwardEntry := by
    obtain ⟨rank, h⟩ := seedSquare.backwardEntry
    exact ⟨.inl rank, .first h⟩

/-- Every parallel scheduler preserves the two comparisons, including
schedules that indefinitely postpone either branch. -/
theorem parallelEquivalent {X Y : Type x} {p : Machine Store X A} {q : Machine Store Y A}
    {a : X} {b : Y} (cmp : Machine.Bilateral.{u,v,x,x,r} p a q b) :
    p.ParallelEquivalent a q b := by
  obtain ⟨i, hi⟩ := cmp.forwardEntry
  obtain ⟨j, hj⟩ := cmp.backwardEntry
  exact ⟨Proofs.Semantics.Brookes.Divergence.Simulation.Uniformity.parallelRefines cmp.forward hi,
    Proofs.Semantics.Brookes.Divergence.Simulation.Uniformity.parallelRefines cmp.backward hj⟩

end Machine.Bilateral

end Silmaril.Semantics.Brookes.Divergence
