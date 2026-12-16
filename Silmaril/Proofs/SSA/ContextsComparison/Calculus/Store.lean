module

public import Silmaril.SSA.ContextsComparison.Calculus.Defs
public import Silmaril.SSA.ContextsComparison.Stores.Thms
import Silmaril.Proofs.SSA.ContextsComparison.Calculus.Havoc

/-! # Removing a store up to the transformed exit of concurrent §4.11 -/

public section

namespace SSA.ContextsComparison.Calculus.Proofs

open Nom Ref SepAlg SSA.Std
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

local notation "T" => thr 𝔸
local notation "D" => CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)

variable {Γ : Ctx sig} {k : sig.LTy} {L : LTyR (thr 𝔸).parts Γ k} {b : Bool}
  {A : sig.Ty} {t : CTm (thr 𝔸) Γ k (.lab (.arr A))} {F : CAssn (thr 𝔸) (A :: Γ)} {φ : Fx}
  {l : Tm sig .pure Γ (.base .loc)}

/-- Both regions are literally substituted at the stoup. There is
no assumption that the untransformed receiver ignores the cell. -/
theorem dead_up_to (w : Tm sig .pure Γ (.base .val)) (v : Tm sig .pure Γ A)
    (ht : D (.lab .part L t (.arr A ((liftA T (ptAny l).wk).star F) φ))) :
    let j : CTm T Γ (.arr A) .reg := .app .stoup v
    let η := hv (ptAny l).wk t
    D (.eqReg b L ((CTm.op SEOp.write (.pair l w) j.wk).ssubst η) (j.ssubst η)
      ((liftA T (ptAny l)).star (F.subst v))) := by
  have cl : CLaw.SubstClosed (eff 𝔸) (ax 𝔸) := CLaw.substClosed ax_substClosed
  have hd : ∀ γ, ((((ptAny (𝔸 := 𝔸) l).wk (A := A)).wk (A := .unit)).fam γ).Determinate := by
    intro γ
    change (((ptAny (𝔸 := 𝔸) l).wk (A := .unit)).fam γ.1).Determinate
    rw [fam_ptAny_wk]
    exact ptAnyF_determinate _
  have h := hv_typed cl hd ht
  have e := hv_idem (b := b) cl hd ht
  have eq := ignores_app cl hd h (.effLab (.symmLab e) rfl rfl) v
  have typed := CDer.app (ε := Fx.none) .part h v (Fx.le_refl _)
  have pre : ((liftA T (ptAny l).wk).star F).subst v = (liftA T (ptAny l)).star (F.subst v) := rfl
  have cell : (ptAny (𝔸 := 𝔸) l).wk.subst v = ptAny l := rfl
  rw [pre] at eq typed
  rw [cell] at eq
  exact Stores.dead_store w typed eq

end SSA.ContextsComparison.Calculus.Proofs
