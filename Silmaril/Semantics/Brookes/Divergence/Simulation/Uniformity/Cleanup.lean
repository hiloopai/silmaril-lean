module

public import Silmaril.Semantics.Brookes.Divergence.Simulation.Uniformity.Bilateral
import Silmaril.Proofs.Semantics.Brookes.Divergence.Simulation.Uniformity.Cleanup

public section

namespace Silmaril.Semantics.Brookes.Divergence

universe u v w x y z d r k

namespace Machine.Bilateral

variable {Store : Type u} {A : Type v} {B : Type w} {X : Type x} {Y : Type y}
  {p : Machine Store X A} {q : Machine Store Y A} {x : X} {y : Y}

/-- Match a bind whose continuation depends on the return of either seed. -/
@[expose] def bindIndexed
    {L : A → Type z} {M : A → Type d}
    {left : ∀ a, Machine Store (L a) B} {right : ∀ a, Machine Store (M a) B}
    {entry : ∀ a, L a} {entry' : ∀ a, M a}
    (seed : Machine.Bilateral.{u,v,x,y,r} p x q y)
    (next : ∀ a, Machine.Bilateral.{u,w,z,d,k} (left a) (entry a) (right a) (entry' a)) :
    Machine.Bilateral.{u,w,max x v z,max y v d,max r v k}
      (p.bind (Machine.indexed left) (fun a => ⟨a, entry a⟩)) (.inl x)
      (q.bind (Machine.indexed right) (fun a => ⟨a, entry' a⟩)) (.inl y) where
  forward := seed.forward.bind (Machine.WeakSimulation.indexed fun a => (next a).forward)
    (fun a => ⟨a, entry a⟩) (fun a => ⟨a, entry' a⟩) (by
      intro a
      obtain ⟨r, h⟩ := (next a).forwardEntry
      exact ⟨⟨a, r⟩, .member h⟩)
  backward := seed.backward.bind (Machine.WeakSimulation.indexed fun a => (next a).backward)
    (fun a => ⟨a, entry' a⟩) (fun a => ⟨a, entry a⟩) (by
      intro a
      obtain ⟨r, h⟩ := (next a).backwardEntry
      exact ⟨⟨a, r⟩, .member h⟩)
  forwardEntry := by
    obtain ⟨r, h⟩ := seed.forwardEntry
    exact ⟨.inl r, .first h⟩
  backwardEntry := by
    obtain ⟨r, h⟩ := seed.backwardEntry
    exact ⟨.inl r, .first h⟩

/-- Mapping a return agrees with explicitly dispatching to the appropriate
returning continuation. The dispatch can be erased only once. -/
def mapReturn_bindReturning (p : Machine Store X A) (x : X) (f : A → B) :
    Machine.Bilateral.{u,w,x,max x v,0} (p.mapReturn f) x
      (p.bind (Machine.indexed fun a => Machine.returning (f a)) (fun a => ⟨a, ()⟩)) (.inl x) where
  forward :=
    { Rank := Nat
      decrease := (· < ·)
      wellFounded := Nat.lt_wfRel.wf
      relates := Proofs.Semantics.Brookes.Divergence.Simulation.Uniformity.ReturnRel p
      step := by
        intro _ _ _ _ _ _ _ h hs hr
        exact Proofs.Semantics.Brookes.Divergence.Simulation.Uniformity.cleanupForwardStep p f h hs hr
      returns := by
        intro _ _ _ _ h ret s
        exact Proofs.Semantics.Brookes.Divergence.Simulation.Uniformity.cleanupForwardReturns p f h ret s }
  backward :=
    { Rank := Nat
      decrease := (· < ·)
      wellFounded := Nat.lt_wfRel.wf
      relates := fun r y x => Proofs.Semantics.Brookes.Divergence.Simulation.Uniformity.ReturnRel p r x y
      step := by
        intro _ _ _ _ _ _ _ h hs hr
        exact Proofs.Semantics.Brookes.Divergence.Simulation.Uniformity.cleanupBackwardStep p f h hs hr
      returns := by
        intro _ _ _ _ h ret s
        exact Proofs.Semantics.Brookes.Divergence.Simulation.Uniformity.cleanupBackwardReturns p f h ret s }
  forwardEntry := ⟨1, Proofs.Semantics.Brookes.Divergence.Simulation.Uniformity.ReturnRel.running x⟩
  backwardEntry := ⟨1, Proofs.Semantics.Brookes.Divergence.Simulation.Uniformity.ReturnRel.running x⟩

end Machine.Bilateral

end Silmaril.Semantics.Brookes.Divergence
