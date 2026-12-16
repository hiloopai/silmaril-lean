module

public import Silmaril.Calculi.IndexedKrishnaswami.Regions.Relational.Signature
public import Silmaril.Calculi.IndexedKrishnaswami.Regions.Relational.Classes
import Silmaril.Proofs.Calculi.IndexedKrishnaswami.Regions.Relational.Restriction

/-! # Native Freyd reducts and validation of linked SSA equations -/

@[expose] public section

namespace SSA.Indexed.MLIR.Regions.Relational

open CategoryTheory
open Silmaril.SSA.CalculusInstitution.Freyd (restrict)
open Silmaril.MLIR.Institution (Model Equation)

/-- Interpret a first-order reduct or restrict the relational interpretation. -/
theorem interp_reduct {S T : Silmaril.MLIR.Institution.Signature false} (f : S ⟶ T) (M : Model T) :
    interp (M.reduct f) = restrict (sigMap f) (interp M) :=
  Silmaril.Proofs.Calculi.IndexedKrishnaswami.Regions.Relational.interp_reduct f M

variable {S T : Vocabulary}

theorem native_reduct (f : S ⟶ T) (M : Model T) :
    interp (standard (M.reduct f)) = restrict (nativeSignatures.map f) (interp (standard M)) :=
  (congrArg interp (standard_reduct f M)).trans (interp_reduct (rename f) (standard M))

namespace Linked

/-- All relational interpretations of arbitrary native SSA signatures. -/
abbrev semantics := Provable.fragment.inFamily (fun _ : Unit => world)

def model (M : Model S) : (semantics.room (nativeSignatures.obj S)).Mod :=
  ⟨⟨(), interp (standard M)⟩⟩

def compile (e : Equation S) :
    Silmaril.SSA.CalculusInstitution.Equation Provable.language (nativeSignatures.obj S) :=
  ⟨(ports e.context, ports e.results), canonical (lower e.lhs), canonical (lower e.rhs)⟩

theorem model_reduct (f : S ⟶ T) (M : Model T) :
    (semantics.reduct (nativeSignatures.map f)).obj (model M) = model (M.reduct f) :=
  congrArg (fun I => (⟨⟨(), I⟩⟩ : (semantics.room (nativeSignatures.obj S)).Mod)) (native_reduct f M).symm

/-- A local equation with an explicit import link is tested by the
existing Freyd evaluator in the ambient standard model. -/
theorem satisfaction (f : S ⟶ T) (M : Model T) (e : Equation S) :
    (semantics.room (nativeSignatures.obj T)).Sat (model M)
      ⟨_, nativeSignatures.map f, compile e⟩ ↔ (e.map f).Holds M := by
  change semantics.Holds ((semantics.reduct (nativeSignatures.map f)).obj (model M)) (compile e) ↔ _
  rw [model_reduct]
  exact (agree (M.reduct f) e).trans (Silmaril.MLIR.Institution.satisfaction f M e).symm

end Linked
end SSA.Indexed.MLIR.Regions.Relational
