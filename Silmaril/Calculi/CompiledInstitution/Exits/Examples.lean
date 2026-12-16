module

public import Silmaril.Calculi.CompiledInstitution.Exits.Separation
public import Silmaril.Calculi.CompiledInstitution.Exits.Indexed
import Silmaril.Proofs.Calculi.CompiledInstitution.Exits.Jump

/-! Numbering matters even when every payload has the same type and value. -/

@[expose] public section
namespace Silmaril.SSA.CompiledInstitution.Exits.Examples

open CalculusInstitution
open _root_.SSA (Sig Rgn)
open Calculi.SSABridge Relational

variable (S : Sig)

def pairOfExits : Interface S := ([], [.unit, .unit])

def jump (older : Bool) : Rgn S [] [.unit, .unit] :=
  .br (if older then .s .z else .z) .unit

def chooseExit : Equation tree.language S :=
  ⟨pairOfExits S, jump S false, jump S true⟩

noncomputable def chooseGraphExit : Equation graph.language S :=
  ⟨pairOfExits S, (jump S false).strict.erase, (jump S true).strict.erase⟩

variable {S}

theorem jump_iff (M : Model S) (older : Bool) (d : M.interp.ctx []) (l : Nat)
    (v : Isotope.Value (Atom M.interp)) :
    returns M [] (tree.emit (j := pairOfExits S) (jump S older)) d l v ↔ l = older.toNat ∧ v = .unit :=
  Proofs.jump_iff M older d l v

theorem tree_separated (M : Model S) :
    ¬ tree.target.Holds M (tree.compile.equation S (chooseExit S)) := by
  intro h
  have left := (jump_iff M false PUnit.unit 0 .unit).mpr ⟨rfl, rfl⟩
  exact Nat.zero_ne_one ((jump_iff M true PUnit.unit 0 .unit).mp ((congrFun₃ h PUnit.unit 0 .unit).mp left)).1

theorem graph_separated (M : Model S) :
    ¬ graph.target.Holds M (graph.compile.equation S (chooseGraphExit S)) :=
  fun h => tree_separated M
    ((flatten_returns (jump S false) M).symm.trans (h.trans (flatten_returns (jump S true) M)))

theorem empty_exits (P : Presentation) (M : Model S) (Γ : _root_.SSA.Ctx S)
    (r : P.image S (Γ, [])) (d : M.interp.ctx Γ) (l : Nat) (v : Isotope.Value (Atom M.interp)) :
    ¬ returns M Γ r.val d l v := by
  obtain ⟨a, ha⟩ := r.property
  rw [← ha, P.returns_emit (j := (Γ, [])) M a]
  simp

end Silmaril.SSA.CompiledInstitution.Exits.Examples
