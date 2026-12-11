module

public import Silmaril.Logic.Isabelle.Logics.ILL.Inventory.Defs
import Silmaril.Proofs.Logic.Isabelle.Logics.ILL.Inventory.Exact
import Silmaril.Proofs.Logic.Isabelle.Logics.ILL.Inventory.Check

/-! # Exact characterization of all three released judgments without external assumptions -/

public section

namespace Silmaril.Logic.Isabelle.Logics.ILL.Inventory

open CategoryTheory
universe u

theorem locallySound : system.LocallySound observes :=
  Proofs.Logic.Isabelle.Logics.ILL.Inventory.locallySound

theorem derives_iff_valid (j : Judgment) : system.derives [] j ↔ ∀ p, observes p j :=
  ⟨fun h p => Consequence.DerivationSystem.derives_soundFor locallySound _ _ h p
      (fun _ hm => (List.not_mem_nil hm).elim),
    Proofs.Logic.Isabelle.Logics.ILL.Inventory.complete⟩

theorem check_iff (j : Judgment) : check j = true ↔ system.derives [] j :=
  (Proofs.Logic.Isabelle.Logics.ILL.Inventory.check_iff j).trans (derives_iff_valid j).symm

theorem check_iff_pure (j : Judgment) :
    check j = true ↔ (logic.{0} axioms).Derives Ground.signature ∅ (sentence j) :=
  (check_iff j).trans (Ground.derives_empty_iff system code j)

theorem sat_expand (p : Formula) (j : Judgment) :
    ((rooms.{u} axioms).obj Ground.signature).Sat
      (Ground.expand system code (Ground.theoryOf locallySound p)) (sentence j) ↔ observes p j :=
  Ground.concrete_iff code locallySound p j

noncomputable def iso :
    Ground.concrete.{u} observes ≅ Ground.concreteFragment.{u} code locallySound :=
  Ground.concreteIso code locallySound

end Silmaril.Logic.Isabelle.Logics.ILL.Inventory
