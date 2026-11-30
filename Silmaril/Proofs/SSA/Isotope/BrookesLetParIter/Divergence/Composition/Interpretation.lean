module

public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Composition.Defs
public import Silmaril.Semantics.Brookes.Divergence.Composition.Thms

public section

namespace Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Composition

open Silmaril.Isotope
open Silmaril.Isotope.BrookesLetParIter
open Silmaril.Isotope.BrookesLetParIter.Divergence
open Silmaril.Semantics.Brookes
open Silmaril.Semantics.Brookes.Divergence

theorem completed_evalIterMachines {A B : SCType} {X : Type} {Y : value A → Type}
    (seed : Machine Store X (value A))
    (body : (a : value A) → Machine Store (Y a) (value (coprod B A)))
    (entry : (a : value A) → Y a) (start : X) :
    (evalIterMachines (A := A) (B := B) seed body entry).completed (.inl start) =
      Parallel.evalIter (A := A) (B := B) (seed.completed start)
        (fun a => (body a).completed (entry a)) := by
  calc
    _ = (seed.completed start).bind (Behavior.iterate fun a => (body a).completed (entry a)) :=
      Machine.completed_iterateMachines (A := value A) (B := value B) seed body entry start
    _ = _ := by
      change _ = (seed.completed start).bind
        (Behavior.iterate fun a => ((body a).completed (entry a)).bind Behavior.ret)
      apply congrArg (fun f : value A → Behavior Store (value B ⊕ value A) =>
        (seed.completed start).bind (Behavior.iterate f))
      funext a
      exact (Behavior.bind_ret ((body a).completed (entry a))).symm

end Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Composition
