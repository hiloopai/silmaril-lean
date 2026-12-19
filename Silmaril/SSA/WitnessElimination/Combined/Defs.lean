module

public import Silmaril.SSA.WitnessElimination.Defs
public import Silmaril.SSA.WitnessPackets.Fresh.Defs
public import Silmaril.SSA.WitnessViews.Defs

/-! Independent work on Neel Krishnaswami's original *ssa-v2*
label equations. See `NOTICES/KrishnaswamiSSA`. -/

@[expose] public noncomputable section
namespace SSA.WitnessElimination
open Ref SSA.Std
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A Y : sig.Ty}

/-- Keep all witnesses on components missed by the pure expressions. -/
def pending (P : Assn (model N) (A :: Y :: Γ)) (es : List (Tm sig .pure Γ Y)) :=
  P.and ((remaining P es).map (fun δ => (δ.1.1, δ.2)) (fun _ _ => rfl))

/-- Check each leaf independently. An entry may use a reversible
witness, only pure expressions, or pure expressions followed by a
fresh cell on the pending components. -/
def Entries : {k : sig.LTy} → LTyR (model N) (Y :: Γ) k → Prop
  | _, .top => True
  | _, .prod M U => Entries M ∧ Entries U
  | _, .arr A P _ =>
      (WitnessViews.Reads P ∧ WitnessViews.Reads (WitnessPackets.swap P)) ∨
      ∃ es, (remaining P es).Entails .bot ∨
        Nonempty (WitnessPackets.Fresh.Code N A) ∧ ∃ Z, WitnessPackets.Fresh.Enough (pending P es) Z

end SSA.WitnessElimination
