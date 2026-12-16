module

public import Silmaril.SSA.Refinement.Outbox.Standard
public import Silmaril.SSA.Refinement.NaturalOrder.Defs
public import Silmaril.SSA.Refinement.ClosedOutcomes.Thms

/-! # A returning child in the standard heap

Independent Silmaril example testing the domain proposed in **Neel Krishnaswami**’s
*ssa-v2*, `notes/concurrent/refinement.md` §§4.6, 4.11–4.12,
revision `5f29657e4c03b9bd407e591ba9a912bad3c82c35`. See `NOTICES/KrishnaswamiSSA`. -/

@[expose] public section
noncomputable section

namespace SSA.Refinement.SchedulerAdequacy.ReturningChild

open Nom SepAlg Pool Outbox.N5
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]

/-- Give the child the empty part. Its declared stop part is the cell
retained by the parent, but its actual next instruction is return. -/
def spawn (l : A) (r : A → Code A) : Code A :=
  Tree.node ⟨.inr .fork, (NaturalOrder.N7.emptyF A, zero l)⟩
    (Sum.elim (fun t => joinN t (r t)) (fun _ => Tree.ret .unit))

def once (l : A) : Code A := spawn l fun _ => Tree.ret .unit

/-- The erased main reaches bottom after consuming the handle. -/
def spin (l : A) : Code A := spawn l fun _ => ⊥

/-- The second join requests an already consumed handle on the scheduler. -/
def twice (l : A) : Code A := spawn l fun t => joinN t ⊥

end SSA.Refinement.SchedulerAdequacy.ReturningChild
