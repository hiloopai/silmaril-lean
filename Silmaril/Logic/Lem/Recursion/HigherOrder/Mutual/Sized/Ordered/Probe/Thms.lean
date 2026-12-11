module

public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Sized.Ordered.Probe.Defs
public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Sized.Ordered.Transfer
import Silmaril.Proofs.Logic.Lem.Recursion.HigherOrder.Mutual.Sized.Ordered.Probe

/-! # First-match agreement at every width, type and pair of dictionaries -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Sized.Ordered.Probe
open Core
open Tick (previous header Rows)

variable (v : header.Index) (δ : TyEnv 1)

theorem runtime_step (f : Rows (U := previous.types) v δ) :
    letI := previous.types; step (group.bodies Tick.program.vectors v) previous.runtime δ f = Tick.next false v δ f :=
  Proofs.runtime v δ f

theorem generic_step {U : TypeModel} (f : Rows (U := U) v δ) :
    step (group.bodies Tick.program.vectors v) (@Elaboration.World.model previous U) δ f = Tick.next false v δ f :=
  Proofs.generic v δ f

theorem unfolds (f g : Rows (U := previous.types) v δ) :
    letI := previous.types
    Unfolds group Tick.types v δ f g ↔ Tick.next false v δ f = g :=
  (unfolds_iff group Tick.types Tick.program.vectors Tick.program.faithful v δ f g).trans
    (iff_of_eq (congrArg (· = g) (runtime_step v δ f)))

def program : Program group .unit :=
  Tick.program.transfer group
    (fun v δ => funext fun f => (runtime_step v δ f).trans (Tick.runtime_step v δ _ false f).symm)
    (fun [_] v δ => funext fun f => (generic_step v δ f).trans (Tick.generic_step v δ f).symm)

theorem same : (group.primitives program).reference = ((Tick.origin false).primitives Tick.program).reference := rfl

end Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Sized.Ordered.Probe
