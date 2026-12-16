module

public import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Traces.Machine
import Silmaril.Proofs.Calculi.MLIRSSA.Ordered.Loops.Traces.Steps
import Silmaril.Proofs.Calculi.MLIRSSA.Ordered.Loops.Traces.Progress

public section

namespace Silmaril.MLIRSSA.Ordered.Loops.Traces.Proofs

open Silmaril.SSA.RVSDG (Dialect)
open _root_.SSA (Tree)

variable {V : Type} {D : Dialect.{0,0} V PUnit} {M : Model D} {b : Row V}

theorem ret_iff (q : Config M b) (r : Result M b) :
    denote q = Tree.ret r ↔ First q (.done r) := by
  refine ⟨fun eq => ?_, fun first => first_sound first⟩
  obtain ⟨h, first⟩ := first_complete (eq ▸ (Tree.bot_ne_ret r).symm : denote q ≠ ⊥)
  have he := (first_sound first).symm.trans eq
  cases h with
  | done y => exact Tree.ret_inj he ▸ first
  | ask a k => exact (Tree.ret_ne_node r a _ he.symm).elim

theorem node_iff (q : Config M b) (a : Request M) (f : Reply M a → Behavior M b) :
    denote q = Tree.node a f ↔ ∃ k, First q (.ask a k) ∧ denote ∘ k = f := by
  constructor
  · intro eq
    obtain ⟨h, first⟩ := first_complete (eq ▸ (Tree.bot_ne_node a f).symm : denote q ≠ ⊥)
    have he := (first_sound first).symm.trans eq
    cases h with
    | done y => exact (Tree.ret_ne_node y a _ he).elim
    | ask a' k =>
      have e : a' = a := Tree.node_act_inj he
      subst a'
      exact ⟨k, first, Tree.node_inj he⟩
  · rintro ⟨k, first, rfl⟩
    exact first_sound first

theorem silent_iff (q : Config M b) : denote q = ⊥ ↔ Silent q := by
  rw [silent_iff_no_first]
  refine ⟨?_, fun h => Classical.byContradiction fun ne => h (first_complete ne)⟩
  rintro e ⟨h, first⟩
  have he := e.symm.trans (first_sound first)
  cases h with
  | done r => exact Tree.bot_ne_ret r he
  | ask a k => exact Tree.bot_ne_node a _ he

end Silmaril.MLIRSSA.Ordered.Loops.Traces.Proofs
