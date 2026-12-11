module

public import Silmaril.Calculi.ForspCategory.Observation.Defs
import Silmaril.Proofs.Calculi.ForspCategory.Observation

/-! # Equality of the observed semantics functors -/

public section
namespace Silmaril.Calculi.ForspCategory

open CategoryTheory Forsp Elgot
open ForspElgot (Interpretation openTree relational)

universe u

variable {S D P W : Type} [DecidableEq S] (rules : Rules S W) (spec : PrimSpec S D P W)

theorem treeSemantics_observed :
    (openTree rules).semantics ⋙ treeRelations spec = semantics rules spec :=
  Functor.hext (fun _ => rfl) (fun _ _ f => heq_of_eq (Proofs.treeRelation rules spec f))

theorem setSemantics_observed :
    (Interpretation.mk (A := Carriers.lists S D P W) rules (relational spec)).semantics ⋙ setRelations =
      semantics rules spec :=
  Functor.hext (fun _ => rfl) (fun _ _ f => heq_of_eq (Proofs.setRelation rules spec f))

variable {m : Type → Type u} [Monad m] [Iterate m]

/-- Observe effects by an iteration morphism that agrees exactly at each primitive request. -/
theorem elgotSemantics_observed [LawfulMonad m] [LawfulElgotMonad m]
    (I : Interpretation (Carriers.lists S D P W) m) (φ : ForspElgot.IterHom m SetM)
    (agree : φ.handler I.handler = relational spec) :
    I.semantics ⋙ φ.kleisli ⋙ setRelations = semantics I.rules spec := by
  rw [← Functor.assoc, I.map_semantics]
  change (Interpretation.mk (A := Carriers.lists S D P W) I.rules (φ.handler I.handler)).semantics ⋙ _ = _
  rw [agree, setSemantics_observed]

theorem project_eq_of_tree_eq (f g : Program rules.quote D P)
    (eq : (openTree rules).semantics.map f.arrow = (openTree rules).semantics.map g.arrow) :
    (project rules spec).map f.arrow = (project rules spec).map g.arrow := by
  apply CategoryTheory.Quotient.sound
  rw [Functor.homRel_iff, ← treeSemantics_observed]
  exact congrArg (treeRelations spec).map eq

namespace Model

open scoped Elgot.Nondet

variable {A : Signature} (M : Model A) (ψ : Sentence A)

/-- Satisfaction in the existing institution is unchanged by observing
allowed returns of the open program. This includes every partial specification. -/
theorem sat_iff_tree :
    M.Sat ψ ↔ M.holdsWith (fun f st r => ForspITree.Returns M.spec
      (ForspITree.code M.rules f.body st) r) ψ := by
  simp only [ForspITree.code_iff]
  rfl

theorem sat_iff_set :
    M.Sat ψ ↔ M.holdsWith (fun f st r => r ∈ₘ
      ForspElgot.code M.rules (ForspElgot.relational M.spec) f.body st) ψ := by
  simp only [ForspElgot.mem_code]
  rfl

/-- A matching observation into the powerset monad suffices. -/
theorem sat_iff_elgot (h : M.Handler m)
    (φ : ForspElgot.IterHom m SetM) (agree : φ.handler h = ForspElgot.relational M.spec) :
    M.Sat ψ ↔ M.holdsWith (fun f st r => r ∈ₘ φ.map
      (ForspElgot.code M.rules h f.body st)) ψ := by
  simp only [ForspElgot.code, ForspElgot.map_denoteConfig, agree]
  exact M.sat_iff_set ψ

end Model
end Silmaril.Calculi.ForspCategory
