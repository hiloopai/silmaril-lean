module

public import Silmaril.Logic.Lem.Recursion.Nominal.Defs
public import Silmaril.Logic.Lem.Recursion.WellFounded.Thms
import Silmaril.Proofs.Logic.Lem.Recursion.Nominal

/-! # Constructor descent for recursive functions -/

public section

namespace Silmaril.Logic.Lem.Recursion.Nominal

open Core

variable {H : Datatype.Header} {G : Datatype.Group H} {I : TypeModel}
  (h : G.Realizes I) (ν : Datatype.Sizes H.lengths) (δ : TyEnv H.params)

theorem occurs_all (P : Node (I := I) ν δ → Prop) (child : Node (I := I) ν δ) (a : Datatype.Field H)
    (v : Val δ (a.type ν)) (atChild : Occurs ν δ child a v)
    (all : Datatype.Field.All ν δ (fun i x => P ⟨i, x⟩) a v) : P child :=
  Proofs.occurs_all ν δ P child a v atChild all

theorem child_wf : WellFounded (Child h ν δ) := Proofs.child_wf h ν δ

/-- Project a mutual call to its structural argument. Other arguments
may change, and different functions can traverse the same sort. -/
@[expose, instance_reducible] def order {α : Type} (project : α → Node (I := I) ν δ) : WellFoundedRelation α :=
  invImage project ⟨Child h ν δ, child_wf h ν δ⟩

end Silmaril.Logic.Lem.Recursion.Nominal
