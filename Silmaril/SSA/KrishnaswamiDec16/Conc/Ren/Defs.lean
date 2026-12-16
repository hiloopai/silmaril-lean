module

public import Silmaril.SSA.Krishnaswami.Conc.Ren.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.Term.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Ref.Ren.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/Ren.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I}

/-- Renaming of a formula in a context. -/
def FmlInD16.ren {Γ Δ : Ctx S} (Q : FmlInD16 T Γ) (ρ : Ren Γ Δ) : FmlInD16 T Δ :=
  Q.map (I.renEnv ρ) (I.renEnv_smul ρ)

@[simp] theorem FmlInD16.ren_at {Γ Δ : Ctx S} (Q : FmlInD16 T Γ) (ρ : Ren Γ Δ) (δ : I.env Δ) :
    (Q.ren ρ).at δ = Q.at (I.renEnv ρ δ) := rfl

namespace CTmD16

/-- Rename the value variables. -/
def ren : {Γ Δ : Ctx S} → {l : S.LTy} → {P : S.CTy} → CTmD16 T Γ l P → Ren Γ Δ → CTmD16 T Δ l P
  | _, _, _, _, .stoup, _ => .stoup
  | _, _, _, _, .fst t, ρ => .fst (t.ren ρ)
  | _, _, _, _, .snd t, ρ => .snd (t.ren ρ)
  | _, _, _, _, .pair t s, ρ => .pair (t.ren ρ) (s.ren ρ)
  | _, _, _, _, .top, _ => .top
  | _, _, _, _, .lam r, ρ => .lam (r.ren ρ.lift)
  | _, _, _, _, .fix s t, ρ => .fix (s.ren ρ) (t.ren ρ)
  | _, _, _, _, .app t v, ρ => .app (t.ren ρ) (v.ren ρ)
  | _, _, _, _, .let_ v r, ρ => .let_ (v.ren ρ) (r.ren ρ.lift)
  | _, _, _, _, .op f v r, ρ => .op f (v.ren ρ) (r.ren ρ.lift)
  | _, _, _, _, .letpair v r, ρ => .letpair (v.ren ρ) (r.ren ρ.lift.lift)
  | _, _, _, _, .case v r₁ r₂, ρ => .case (v.ren ρ) (r₁.ren ρ.lift) (r₂.ren ρ.lift)
  | _, _, _, _, .abort v, ρ => .abort (v.ren ρ)
  | _, _, _, _, .slet t u, ρ => .slet (t.ren ρ) (u.ren ρ)
  | _, _, _, _, .observe A P r, ρ => .observe A (P.ren ρ.lift) (r.ren ρ.lift)
  | _, _, _, _, .fork P Q c r, ρ => .fork (P.ren ρ) (Q.ren ρ) (c.ren ρ) (r.ren ρ.lift)
  | _, _, _, _, .join v r, ρ => .join (v.ren ρ) (r.ren ρ)
  | _, _, _, _, .detach v r, ρ => .detach (v.ren ρ) (r.ren ρ)
  | _, _, _, _, .newlock R r, ρ => .newlock (R.ren ρ) (r.ren ρ.lift)
  | _, _, _, _, .acquire v r, ρ => .acquire (v.ren ρ) (r.ren ρ)
  | _, _, _, _, .release v r, ρ => .release (v.ren ρ) (r.ren ρ)
  | _, _, _, _, .destroy v r, ρ => .destroy (v.ren ρ) (r.ren ρ)

/-- Weaken by one variable. -/
abbrev wk {Γ : Ctx S} {l : S.LTy} {P : S.CTy} {A : S.Ty} (t : CTmD16 T Γ l P) : CTmD16 T (A :: Γ) l P :=
  t.ren Ren.wk

end CTmD16

end Ref

end SSA
