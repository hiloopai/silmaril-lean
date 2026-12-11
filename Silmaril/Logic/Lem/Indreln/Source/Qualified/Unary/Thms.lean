module

public import Silmaril.Logic.Lem.Indreln.Source.Qualified.Unary.Defs
import Silmaril.Proofs.Logic.Lem.Indreln.Source.Qualified.Unary

/-! # A unary qualified relation equals its guard at every assignment -/

public section
namespace Silmaril.Logic.Lem.Indreln.Source.Qualified.Unary.Guard
open Core
variable {w : Elaboration.World} {c : Context w} {ns : Elaboration.Namespace} {m : Surface.Relation}
  {b : Domain c ns m} {r : Row} (u : Guard b r) {T : TypeModel} (M : @Model T w.frag)
  (data : M.reduct w.data = Data.model) (lists : M.reduct w.lists = Lists.model)

include data lists

theorem admitted : u.family.Admitted M :=
  fun v δ ds X Y _ i xs h => (Proofs.step u M data lists v δ ds Y i xs).mpr
    ((Proofs.step u M data lists v δ ds X i xs).mp h)

theorem value (v : b.header.Index) (δ : TyEnv b.base.params.types.length) (ds : b.header.Dictionaries (T := T) v δ) :
    b.header.observe v δ (u.family.definitions.model (Compile.model M)) ds 0 = u.method v M δ ds := by
  erw [u.family.compiled M (u.admitted M data lists), u.family.read]
  apply applyPred_ext; intro xs
  change xs ∈ relations (characteristic _) 0 ↔ _
  erw [relations_characteristic, ← Indreln.Positive.unfoldAt]
  exact Proofs.step u M data lists v δ ds _ 0 xs

end Silmaril.Logic.Lem.Indreln.Source.Qualified.Unary.Guard
