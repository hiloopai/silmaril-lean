module

public import Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Word
public import Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Program

/-! Two finite observations. The allocator sees generations. The scheduler
sees ordered private-name sets, the typed result and the final history. -/

@[expose] public section
namespace Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime

open LifetimeOwnership
open Silmaril.X86.MemoryModel.Tso (Execution)

/-- Pending legacy nodes, lifecycle and layout checks, and successful Sail calls. -/
def Checked (g : History) (h : Alloc.Heap) (es : List Event) (k : Alloc.Heap) : Prop :=
  ∃ q, Execution (Offer 0) (Workers.entry (SSA.RAV.erase g) h) es q ∧ Execution Calls h es k

/-- A raw scheduler observation. No request or reply predicate restricts this run. -/
def Observed (V : View) (g : History) (bs : List (Finset Nat)) (x : SSA.Val Nat) (u : History) : Prop :=
  ∃ τ U, Execution Step ((SSA.RAGhostFree.target program, SSA.RAV.Views.init V), g) bs ((τ, U), u) ∧
    τ.Done x

end Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime
