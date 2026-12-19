module

public import Silmaril.SSA.HandlerChains.Defs
public import Silmaril.SSA.WitnessViews.Defs
import Silmaril.SSA.HandlerChains.Thms
import Silmaril.SSA.WitnessViews.Thms
import Silmaril.Proofs.SSA.WitnessViews.Round

/-! Use the original witness itself as a reversible key with additional
region equations. Independent proof for Neel Krishnaswami's *ssa-v2*.
See `NOTICES/KrishnaswamiSSA`. -/

public noncomputable section
namespace SSA.WitnessViews.Proofs
open Ref SSA.Std HeapTypicality BaseRuleRepair RecordSaturation HandlerChains
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A Y : sig.Ty}
    {P : Assn (model N) (A :: Y :: Γ)} {l : sig.LTy} {L : LTyR (model N) Γ l}
    {t u : RTm (model N) Γ l (.lab (.arr A))} {φ : Fx}

theorem exactKey (T : Specs (model N)) (f : Reads P) (g : Reads (WitnessPackets.swap P))
    (d : TypedEquation (extended T) (effects N) L.wk t.wk u.wk (.arr A P φ)) :
    TypedEquation (extended T) (effects N) L t u (.arr A (hidden P) φ) := by
  let K := ((liftView P Y).and (skip P Y)).ex
  have a : Der (specs N) (effects N) (.lab .part (arr P) (view P).wk (arr K)) := by
    rw [view_wk]
    exact view_lab (R := liftView P Y) (fun δ => f (δ.1.1, δ.2)) (fun _ _ p => p)
  have rd := extend T a
  have sub : P.ex.Entails (K.subst (.var .z)) := by
    rintro ⟨γ, y⟩ w ⟨x, h⟩
    change w ∈ K.sat ((γ, y), (model N).val (Γ := Y :: Γ) (.var .z) (γ, y))
    rw [Model.val_var]
    exact ⟨x, h, h⟩
  have wrap := (Der.effEqLab (M' := arr P) d.equation rfl rfl).congSletLab rd.reflLab
  have e := (Der.congApp (v := .var .z) wrap (fun _ => rfl)).conseqEq sub
  have left := (Der.sletLab d.left rd).app (ε := Fx.none) (.var .z) (Fx.le_refl _)
  have right := (Der.sletLab d.right rd).app (ε := Fx.none) (.var .z) (Fx.le_refl _)
  have ht := Der.exLab d.left
  have hu := Der.exLab d.right
  have v := extend T (view_type f)
  have s := extend T (send_lab g)
  have idEq := extend T (WitnessViews.restore f g)
  have l := Der.sletLab ht v
  have r := Der.sletLab hu v
  have h := arrow_ext l r (left.conseq sub) (right.conseq sub) e
  have result := BaseRecordEquality.cancel_encoding ht hu (.sletLab .stoup v) s idEq l r h
  exact ⟨ht, hu, result.effEqLab rfl rfl⟩

end SSA.WitnessViews.Proofs
