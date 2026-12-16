module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.Ren.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.Term.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/Ren.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

noncomputable section

namespace SSA

open Nom

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I}

namespace CTm9BA

/-- Rename the value variables. -/
def ren : {Γ Δ : Ctx S} → {ξ : Comp Γ} → {ζ : Comp Δ} → {l : S.LTy} → {P : S.CTy} →
    CTm9BA T Γ ξ l P → MRen ξ ζ → CTm9BA T Δ ζ l P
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
abbrev wk {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {P : S.CTy} {A : S.Ty} (t : CTm9BA T Γ ξ l P) : CTm9BA T
    (A :: Γ) ξ.c l P :=
  t.ren MRen.wkC

/-- Weakening by a ghost variable: the values of the term are not changed. -/
def wkG {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {P : S.CTy} {A : S.Ty} (t : CTm9BA T Γ ξ l P) :
    CTm9BA T (A :: Γ) ξ.g l P :=
  t.ren MRen.wkG

end CTm9BA

end Ref

end SSA
