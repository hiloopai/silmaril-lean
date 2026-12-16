module

public import Silmaril.SSA.Krishnaswami9BA.Conc.Ren.Defs
import Silmaril.Proofs.SSA.Krishnaswami9BA.Conc.Ren

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/Ren.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

open Nom

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I}

namespace CTm9BA

/-- The denotation of a renamed term. -/
theorem den_ren : {Γ Δ : Ctx S} → {ξ : Comp Γ} → {ζ : Comp Δ} → {l : S.LTy} → {P : S.CTy} →
    (t : CTm9BA T Γ ξ l P) →
    (ρ : MRen ξ ζ) → (δ : I.env Δ) → (t.ren ρ).den δ = t.den (I.renEnv ρ.all δ) :=
  @proof_den_ren 𝔸 _ _ S W _ I T

theorem den_wk {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {P : S.CTy} {A : S.Ty} (t : CTm9BA T Γ ξ l P)
    (γ : I.env Γ)
    (a : I.ty A) : (t.wk (A := A)).den ((γ, a) : I.env (A :: Γ)) = t.den γ := by
  erw [wk, den_ren, I.renEnv_wk]

theorem den_wkG {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {P : S.CTy} {A : S.Ty} (t : CTm9BA T Γ ξ l P)
    (γ : I.env Γ) (a : I.ty A) : (t.wkG (A := A)).den ((γ, a) : I.env (A :: Γ)) = t.den γ := by
  rw [wkG, den_ren, MRen.wkG_all, I.renEnv_wk]

/-! ### Weakening by a ghost variable, at the formers with a value

The values stay as they are. -/

section WkG

variable {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {A : S.Ty}

theorem wkG_app {B : S.Ty} (t : CTm9BA T Γ ξ l (.lab (.arr B))) (v : Tm S .pure ξ.ctx B) :
    (CTm9BA.app t v).wkG (A := A) = .app t.wkG v := by
  simp only [wkG, ren, MRen.wkG_val, Tm.ren_id]

theorem wkG_let_ {B : S.Ty} (v : Tm S .pure ξ.ctx B) (r : CTm9BA T (B :: Γ) ξ.c l .reg) :
    (CTm9BA.let_ v r).wkG (A := A) = .let_ v (r.ren MRen.wkG.liftC) := by
  simp only [wkG, ren, MRen.wkG_val, Tm.ren_id]

theorem wkG_op (f : S.EOp) (v : Tm S .pure ξ.ctx (S.esrc f))
    (r : CTm9BA T (S.etrg f :: Γ) ξ.c l .reg) :
    (CTm9BA.op f v r).wkG (A := A) = .op f v (r.ren MRen.wkG.liftC) := by
  simp only [wkG, ren, MRen.wkG_val, Tm.ren_id]

theorem wkG_letpair {B C : S.Ty} (v : Tm S .pure ξ.ctx (.prod B C))
    (r : CTm9BA T (C :: B :: Γ) ξ.c.c l .reg) :
    (CTm9BA.letpair v r).wkG (A := A) = .letpair v (r.ren MRen.wkG.liftC.liftC) := by
  simp only [wkG, ren, MRen.wkG_val, Tm.ren_id]

theorem wkG_case {B C : S.Ty} (v : Tm S .pure ξ.ctx (.sum B C)) (r₁ : CTm9BA T (B :: Γ) ξ.c l .reg)
    (r₂ : CTm9BA T (C :: Γ) ξ.c l .reg) :
    (CTm9BA.case v r₁ r₂).wkG (A := A) =
      .case v (r₁.ren MRen.wkG.liftC) (r₂.ren MRen.wkG.liftC) := by
  simp only [wkG, ren, MRen.wkG_val, Tm.ren_id]

theorem wkG_abort (v : Tm S .pure ξ.ctx .zero) :
    (CTm9BA.abort (T := T) (L := l) v).wkG (A := A) = .abort v := by
  simp only [wkG, ren, MRen.wkG_val, Tm.ren_id]

theorem wkG_observe (B : S.Ty) (Q : AssnD16 I (B :: Γ)) (r : CTm9BA T (B :: Γ) ξ.g l .reg) :
    (CTm9BA.observe B Q r).wkG (A := A) =
      .observe B (Q.ren Ren.wk.lift) (r.ren MRen.wkG.liftG) := rfl

theorem wkG_fork (P Q : FmlInD16 T Γ) (c : CTm9BA T Γ ξ (.arr .unit) .reg)
    (r : CTm9BA T (.base T.tid :: Γ) ξ.c l .reg) :
    (CTm9BA.fork P Q c r).wkG (A := A) =
      .fork (P.ren Ren.wk) (Q.ren Ren.wk) c.wkG (r.ren MRen.wkG.liftC) := rfl

theorem wkG_join (v : Tm S .pure ξ.ctx (.base T.tid)) (r : CTm9BA T Γ ξ l .reg) :
    (CTm9BA.join v r).wkG (A := A) = .join v r.wkG := by
  simp only [wkG, ren, MRen.wkG_val, Tm.ren_id]

theorem wkG_detach (v : Tm S .pure ξ.ctx (.base T.tid)) (r : CTm9BA T Γ ξ l .reg) :
    (CTm9BA.detach v r).wkG (A := A) = .detach v r.wkG := by
  simp only [wkG, ren, MRen.wkG_val, Tm.ren_id]

theorem wkG_newlock (R : FmlInD16 T Γ) (r : CTm9BA T (.base T.lck :: Γ) ξ.c l .reg) :
    (CTm9BA.newlock R r).wkG (A := A) = .newlock (R.ren Ren.wk) (r.ren MRen.wkG.liftC) := rfl

theorem wkG_acquire (v : Tm S .pure ξ.ctx (.base T.lck)) (r : CTm9BA T Γ ξ l .reg) :
    (CTm9BA.acquire v r).wkG (A := A) = .acquire v r.wkG := by
  simp only [wkG, ren, MRen.wkG_val, Tm.ren_id]

theorem wkG_release (v : Tm S .pure ξ.ctx (.base T.lck)) (r : CTm9BA T Γ ξ l .reg) :
    (CTm9BA.release v r).wkG (A := A) = .release v r.wkG := by
  simp only [wkG, ren, MRen.wkG_val, Tm.ren_id]

theorem wkG_destroy (v : Tm S .pure ξ.ctx (.base T.lck)) (r : CTm9BA T Γ ξ l .reg) :
    (CTm9BA.destroy v r).wkG (A := A) = .destroy v r.wkG := by
  simp only [wkG, ren, MRen.wkG_val, Tm.ren_id]

end WkG

end CTm9BA

end Ref

end SSA
