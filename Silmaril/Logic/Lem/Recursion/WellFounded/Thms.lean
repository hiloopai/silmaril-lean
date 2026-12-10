module

public import Silmaril.Logic.Lem.Recursion.Lowering.Thms
public import Silmaril.Logic.Lem.Recursion.WellFounded.Defs
import Silmaril.Proofs.Logic.Lem.Recursion.WellFounded

/-! # A well-founded implementation of the least partial semantics -/

public section

namespace Silmaril.Logic.Lem.Recursion.Group

open Core

variable {I : TypeModel} {n k : Nat} {F : Fragment} {S : Signature n k}
  (g : Group F S) (M : Model F) (δ : TyEnv n) {r : Key S δ → Key S δ → Prop}
  (wf : WellFounded r) (h : g.Decreases M r)

theorem evalWF_solves : g.Solves M (g.evalWF M δ wf h) :=
  Proofs.evalWF_solves g M δ wf h

/-- The computed function is independent of the particular termination proof
and relation, since it equals the solution extracted from the least graph. -/
theorem evalWF_eq : g.evalWF M δ wf h = g.solution M δ (g.total_of_decreases M δ wf h) :=
  (g.total_of_decreases M δ wf h).solves_iff.mp (g.evalWF_solves M δ wf h)

variable (order : ∀ δ, WellFoundedRelation (Key S δ))
  (dec : ∀ δ, g.Decreases M (order δ).rel)

/-- Execute recursive globals at each instantiation in the extended fragment. -/
@[expose] def extendWF : Model (F.sum S.fragment) :=
  M.sum (S.model fun δ => g.evalWF M δ (order δ).wf (dec δ))

theorem extendWF_valid : g.Valid (g.extendWF M order dec) :=
  (g.valid_iff _).mpr fun δ => g.evalWF_solves M δ (order δ).wf (dec δ)

theorem extendWF_eq (total : ∀ δ, g.Total M δ) : g.extendWF M order dec = g.extend M total :=
  g.extend_unique _ M total rfl (g.extendWF_valid M order dec)

end Silmaril.Logic.Lem.Recursion.Group
