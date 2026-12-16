module

public import Silmaril.SSA.Krishnaswami9BA.Conc.Ren.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.Term.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/Ren.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

noncomputable section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩}

/-- Renaming of a formula in a context. -/
def FmlIn.ren {Γ Δ : Ctx S} (Q : FmlIn T Γ) (ρ : Ren Γ Δ) : FmlIn T Δ :=
  Q.map (I.renEnv ρ) (I.renEnv_smul ρ)

@[simp] theorem FmlIn.ren_at {Γ Δ : Ctx S} (Q : FmlIn T Γ) (ρ : Ren Γ Δ) (δ : I.env Δ) :
    (Q.ren ρ).at δ = Q.at (I.renEnv ρ δ) := rfl

namespace CTm

/-- Rename the value variables. -/
def ren : {Γ Δ : Ctx S} → {ξ : Comp Γ} → {ζ : Comp Δ} → {l : S.LTy} → {P : S.CTy} →
    CTm T Γ ξ l P → MRen ξ ζ → CTm T Δ ζ l P
  | _, _, _, _, _, _, .stoup, _ => .stoup
  | _, _, _, _, _, _, .fst t, ρ => .fst (t.ren ρ)
  | _, _, _, _, _, _, .snd t, ρ => .snd (t.ren ρ)
  | _, _, _, _, _, _, .pair t s, ρ => .pair (t.ren ρ) (s.ren ρ)
  | _, _, _, _, _, _, .top, _ => .top
  | _, _, _, _, _, _, .lam r, ρ => .lam (r.ren ρ.liftC)
  | _, _, _, _, _, _, .fix s t, ρ => .fix (s.ren ρ) (t.ren ρ)
  | _, _, _, _, _, _, .app t v, ρ => .app (t.ren ρ) (v.ren ρ.val)
  | _, _, _, _, _, _, .let_ v r, ρ => .let_ (v.ren ρ.val) (r.ren ρ.liftC)
  | _, _, _, _, _, _, .op f v r, ρ => .op f (v.ren ρ.val) (r.ren ρ.liftC)
  | _, _, _, _, _, _, .letpair v r, ρ => .letpair (v.ren ρ.val) (r.ren ρ.liftC.liftC)
  | _, _, _, _, _, _, .case v r₁ r₂, ρ => .case (v.ren ρ.val) (r₁.ren ρ.liftC) (r₂.ren ρ.liftC)
  | _, _, _, _, _, _, .abort v, ρ => .abort (v.ren ρ.val)
  | _, _, _, _, _, _, .slet t u, ρ => .slet (t.ren ρ) (u.ren ρ)
  | _, _, _, _, _, _, .observe A P r, ρ => .observe A (P.ren ρ.all.lift) (r.ren ρ.liftG)
  | _, _, _, _, _, _, .fork P Q c r, ρ =>
    .fork (P.ren ρ.all) (Q.ren ρ.all) (c.ren ρ) (r.ren ρ.liftC)
  | _, _, _, _, _, _, .join v r, ρ => .join (v.ren ρ.val) (r.ren ρ)
  | _, _, _, _, _, _, .detach v r, ρ => .detach (v.ren ρ.val) (r.ren ρ)
  | _, _, _, _, _, _, .newlock R r, ρ => .newlock (R.ren ρ.all) (r.ren ρ.liftC)
  | _, _, _, _, _, _, .acquire v r, ρ => .acquire (v.ren ρ.val) (r.ren ρ)
  | _, _, _, _, _, _, .release v r, ρ => .release (v.ren ρ.val) (r.ren ρ)
  | _, _, _, _, _, _, .destroy v r, ρ => .destroy (v.ren ρ.val) (r.ren ρ)

/-- Weaken by one variable. -/
abbrev wk {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {P : S.CTy} {A : S.Ty} (t : CTm T Γ ξ l P) : CTm T
    (A :: Γ) ξ.c l P :=
  t.ren MRen.wkC

/-- Weakening by a ghost variable: the values of the term are not changed. -/
def wkG {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {P : S.CTy} {A : S.Ty} (t : CTm T Γ ξ l P) :
    CTm T (A :: Γ) ξ.g l P :=
  t.ren MRen.wkG

end CTm

end Ref

end SSA.Designated
