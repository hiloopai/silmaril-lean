module

public import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Traces.Compiler
public import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Traces.Machine
import Silmaril.Proofs.Calculi.MLIRSSA.Ordered.Loops.Traces.Heads
import Silmaril.Proofs.Calculi.MLIRSSA.Ordered.Loops.Traces.Steps

/-! # Exact correspondence between machine boundaries and tree roots -/

public section

namespace Silmaril.MLIRSSA.Ordered.Loops.Traces

open Silmaril.SSA.RVSDG (Dialect)
open Silmaril.SSA.RVSDG.MLIR.Graph.Feedback (Code)
open _root_.SSA (Tree)

variable {V : Type} {D : Dialect.{0,0} V PUnit} {M : Model D} {g : Scope V} {b : Row V}

theorem poll_add (m n : Nat) (q : Config M b) :
    poll (m + n) q = (poll m q).elim Sum.inl (poll n) :=
  drive_add advance m n q

theorem first_iff_poll (q : Config M b) (h : Head M b) :
    First q h ↔ ∃ n, poll n q = .inl h :=
  reach_drive advance

theorem lower_start (c : Code D g b) (env : Env M g) (s : M.State) :
    target M (lower c) env s = denote (start M c env s) :=
  (lower_tree M c env s).trans (Tree.bind_ret _).symm

theorem advance_eq (q : Config M b) :
    denote q = (advance q).elim Head.denote denote :=
  Proofs.advance_eq q

theorem first_sound {q : Config M b} {h : Head M b} (first : First q h) :
    denote q = h.denote :=
  Proofs.first_sound first

theorem ret_iff (q : Config M b) (r : Result M b) :
    denote q = Tree.ret r ↔ First q (.done r) :=
  Proofs.ret_iff q r

/-- The same request is reached after finitely many internal steps.
The entire continuation agrees at every reply. -/
theorem node_iff (q : Config M b) (a : Request M) (f : Reply M a → Behavior M b) :
    denote q = Tree.node a f ↔ ∃ k, First q (.ask a k) ∧ denote ∘ k = f :=
  Proofs.node_iff q a f

/-- Bottom means an actual infinite sequence of internal transitions,
even when control remains inside a nested activation. -/
theorem silent_iff (q : Config M b) : denote q = ⊥ ↔ Silent q :=
  Proofs.silent_iff q

theorem silent_iff_no_first (q : Config M b) : Silent q ↔ ¬ ∃ h, First q h :=
  Proofs.silent_iff_no_first q

end Silmaril.MLIRSSA.Ordered.Loops.Traces
