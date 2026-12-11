module

public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Sized.Ordered.Probe.Defs
import all Silmaril.Logic.Lem.Shallow.Notation
import all Silmaril.Logic.Lem.Pattern.Resolver.Defs
import all Init.Data.String.Defs

namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Sized.Ordered.Probe.Proofs
open Core
open scoped Shallow
open Tick (previous header Rows)

variable {U : TypeModel} (v : header.Index) (δ : TyEnv 1)

public theorem generic (f : Rows (U := U) v δ) :
    step (group.bodies Tick.program.vectors v) (@Elaboration.World.model previous U) δ f = Tick.next false v δ f := by
  suffices e : ∀ i, env (step (group.bodies Tick.program.vectors v) (@Elaboration.World.model previous U) δ f) i =
      env (Tick.next false v δ f) i from funext fun x => congrFun (e x.1) x.2
  refine Fin.forall_fin_two.mpr ?_
  constructor <;> funext p q flag x xs <;> change Bool at flag <;> cases flag <;> lem_rfl

public theorem runtime (f : Rows (U := previous.types) v δ) :
    letI := previous.types; step (group.bodies Tick.program.vectors v) previous.runtime δ f = Tick.next false v δ f := by
  let _ := previous.types
  suffices e : ∀ i, env (step (group.bodies Tick.program.vectors v) previous.runtime δ f) i =
      env (Tick.next false v δ f) i from funext fun x => congrFun (e x.1) x.2
  refine Fin.forall_fin_two.mpr ?_
  constructor <;> funext p q flag x xs <;> change Bool at flag <;> cases flag <;> lem_rfl

end Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Sized.Ordered.Probe.Proofs
