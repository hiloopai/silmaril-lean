module

public import Silmaril.Calculi.ForspITree.Thms
public import Silmaril.Calculi.ForspMeta.Thms
import Silmaril.Proofs.Calculi.ForspITree.Interpreter
import Silmaril.Proofs.Calculi.ForspITree.Examples

/-! # Self-interpretation and branching observations -/

public section
namespace Silmaril.Calculi.ForspITree
open Forsp Elgot
open ForspTyped.Partial (result)

variable {S D P W : Type} [DecidableEq S] {g : Rules S W} {spec : PrimSpec S D P W}
variable {c : ListConfig S D P W} {v : Outcome S D P W} {n : Nat}
variable {u : Outcome ForspMeta.Name (ForspMeta.Cell S D P W) ForspMeta.Op Unit}

/-- An unbounded host observation encodes exactly a guest result within
the supplied guest budget, including suspension and fault. -/
theorem interpreter_returns_iff :
    Returns (ForspMeta.liftPrim g spec) (denote ForspMeta.rules (ForspMeta.start n c)) u ↔
      ∃ r, Within g spec n c r ∧ ForspMeta.returned r = result u :=
  Proofs.hostReturns

/-- Varying the budget in the quoted input recovers all finite observations
of the unbounded guest tree. The interpreter program is unchanged. -/
theorem guest_returns_iff :
    Returns spec (denote g c) v ↔ ∃ n u,
      Returns (ForspMeta.liftPrim g spec) (denote ForspMeta.rules (ForspMeta.start n c)) u ∧
      ForspMeta.decode (result u) = some (result v) :=
  Proofs.guestReturns

namespace Examples
open ForspMeta.Choice

/-- Resolution of `ask` is silent. All replies share this root. -/
theorem ask_tree :
    denote lang program =
      ITree.vis (.prim () program.store) (fun a => residual lang (Forsp.resume .nil [] a)) :=
  Proofs.askTree

theorem ask_returns (enabled : Bool) (v : Outcome String Nat Unit Nat) :
    Returns (ForspMeta.Choice.spec enabled) (denote lang program) v ↔
      enabled = true ∧ (v = .ok { program.store with world := 1 } ∨
        v = .error (.primitive "refused", { program.store with world := 2 })) :=
  Proofs.askReturns enabled v

theorem ask_blocked : Blocked (ForspMeta.Choice.spec false) (denote lang program) :=
  ⟨_, _, _, ask_tree, by simp [ForspMeta.Choice.spec, ForspMeta.offered, replies]⟩

/-- The same event can continue or request that the primitive be forced again. -/
theorem ask_may_return_and_diverge :
    let again : PrimSpec String Nat Unit Nat := fun p s a =>
      a = (.next, s) ∨ a = (.force (.prim p), s)
    Returns again (denote lang program) (.ok program.store) ∧
      MayDiverge again (denote lang program) :=
  Proofs.askMayReturnAndDiverge

theorem factorial_five :
    ∃ st, Returns (graph Reference.handler)
      (denote Reference.rules (Reference.start (Forsp.Examples.factorial 5))) (.ok st) ∧
      st.stack = [] ∧ st.world.output = [.data 120] := by
  obtain ⟨st, hs, he⟩ := Forsp.Examples.factorial_five
  exact ⟨st, returns_iff.mpr ⟨607, hs⟩, he⟩

theorem omega_diverges :
    MayDiverge (graph Reference.handler)
      (denote Reference.rules (Reference.start Forsp.Examples.omega)) :=
  mayDiverge_iff.mpr Forsp.Examples.omega_diverges

end Examples
end Silmaril.Calculi.ForspITree
