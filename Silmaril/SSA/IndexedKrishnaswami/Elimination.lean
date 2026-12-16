module

public import Silmaril.SSA.IndexedKrishnaswami.Laws
import Silmaril.Proofs.SSA.IndexedKrishnaswami.Elimination

/-!
# Coproduct η in Neel Krishnaswami's native theories

To recover a continuation, specialize it at the injection of each fresh
payload. A strict switch evaluates its input once, including at arity zero.
The additive match specializes the stoup instead of a value variable.
-/

public section

namespace SSA.Indexed

open Silmaril.Proofs.SSA.IndexedKrishnaswami.Elimination

variable {S : Sig} {n : Nat} {Γ : Ctx S} {C : S.Ty} {L : S.LTy}

namespace Iter

theorem cases_eta (A : Fin n → S.Ty) (v : Tm S .imp Γ (sum.fold A))
    (k : Tm S .imp (sum.fold A :: Γ) C) :
    Eqv (cases A v (fun i => k.substTop (inj A i (.var .z)))) (.let_ v k) :=
  strict_eta A v k

theorem cases_eta_pure (A : Fin n → S.Ty) (v : Tm S .pure Γ (sum.fold A))
    (k : Tm S .pure (sum.fold A :: Γ) C) :
    VEqv (cases A v (fun i => k.substTop (inj A i (.var .z)))) (k.subst₁ v) :=
  pure_eta A v k

end Iter

theorem Lab.cases_eta (A : Fin n → S.Ty) (v : Tm S .pure Γ (sum.fold A))
    (k : Reg S (sum.fold A :: Γ) L) :
    LEqv (Lab.cases A v (fun i => k.substTop (Iter.inj A i (.var .z)))) (k.subst₁ v) :=
  lab_eta A v k

namespace EEC

open SSA.EEC (VTy Val Cmp VEq CEq)

variable {Ξ : SSA.EEC.Ctx S} {Δ : SSA.EEC.Stoup S} {X : VTy S.Base}
  {Y : SSA.EEC.CTy S.Base} (U : SSA.EEC.Side S)

theorem vcases_eta (A : Fin n → VTy S.Base) (v : Val S Ξ (sum.fold A))
    (k : Val S (sum.fold A :: Ξ) X) :
    VEq U (vcases A v (fun i => k.substTop (inj A i (.var .z)))) (k.subst₁ v) :=
  val_eta U A v k

theorem ccases_eta (A : Fin n → VTy S.Base) (v : Val S Ξ (sum.fold A))
    (k : Cmp S (sum.fold A :: Ξ) Δ Y) :
    CEq U (ccases A v (fun i => k.substTop (inj A i (.var .z)))) (k.subst₁ v) :=
  cmp_eta U A v k

theorem matchSum_eta (A : Fin n → SSA.EEC.CTy S.Base) (t : Cmp S Ξ Δ (oplus.fold A))
    (k : Cmp S Ξ (some (oplus.fold A)) Y) :
    CEq U (matchSum A t (fun i => k.ssubst (inject A i .stoup))) (k.ssubst t) :=
  comp_eta U A t k

end EEC
end SSA.Indexed
