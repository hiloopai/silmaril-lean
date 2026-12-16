module

public import Silmaril.SSA.LocalOutcomes.Independence.Thms
public import Silmaril.SSA.LocalOutcomes.Typing.Thms
import Silmaril.Proofs.SSA.LocalOutcomes.Regions

/- New proofs for Neel Krishnaswami’s ssa-v2, §§6.4–6.5 of lab-assertions-theory.md.
   See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.LocalOutcomes

open Nom SepAlg Machine Ref
open scoped Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Sg : Specs I} {𝓔 : EffAlg I} {Γ : Ctx S} {l k k' : S.LTy}

/-- Semantic M8. It suffices to give triples, locality and possible outcomes
on the two owned parts. The third region only needs a triple. -/
theorem eqReg_of_local (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W)
    {L : LTyR I Γ l} {A B : S.Ty} {Q₁ : Assn I (A :: Γ)} {Q₂ : Assn I (B :: Γ)}
    {P₁ P₂ F : Assn I Γ} {r₁ : RTm I Γ (.arr A) .reg} {r₂ : RTm I Γ (.arr B) .reg}
    {r : RTm I (B :: A :: Γ) l .reg} {φ₁ φ₂ : Fx}
    (h₁ : TypReg (.arr A Q₁ φ₁) r₁ P₁) (h₂ : TypReg (.arr B Q₂ φ₂) r₂ P₂)
    (h : TypReg L.wk.wk r ((Q₁.wk.star (Q₂.ren Ren.wk.lift)).star F.wk.wk))
    (hL₁ : Region r₁ P₁) (hL₂ : Region r₂ P₂)
    (n₁ : ∀ γ p, p ∈ P₁.sat γ → I.M.Diverges (r₁.den γ) p ∨ ∃ o, I.M.ExitsTo (r₁.den γ) p o)
    (n₂ : ∀ γ p, p ∈ P₂.sat γ → I.M.Diverges (r₂.den γ) p ∨ ∃ o, I.M.ExitsTo (r₂.den γ) p o) :
    EqReg L (.slet (.lam (.slet (.lam r) r₂.wk)) r₁)
      (.slet (.lam (.slet (.lam (r.ren Ren.swap)) r₁.wk)) r₂) ((P₁.star P₂).star F) :=
  Proofs.eqReg_of_local hE hI hW1 h₁ h₂ h hL₁ hL₂ n₁ n₂

/-- Theory §§6.5 and 8.2. Both typings and divergence-sensitive agreement
follow from the three derivations. Only the two prefix effects require
`nb`. No pairwise action independence, termination or determinism is assumed. -/
theorem m8
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hW2 : NomSepAlg.W2 𝔸 W)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (hAx : ∀ {Δ : Ctx S} {z : S.LTy} (L : LTyR I Δ z) (r r' : RTm I Δ z .reg) (P : Assn I Δ),
      Sg.ax L r r' P → EqReg L r r' P)
    (h9 : I9 Sg)
    {L : LTyR I Γ l} {A B : S.Ty} {Q₁ : Assn I (A :: Γ)} {Q₂ : Assn I (B :: Γ)}
    {P₁ P₂ F : Assn I Γ} {r₁ : RTm I Γ (.arr A) .reg} {r₂ : RTm I Γ (.arr B) .reg}
    {r : RTm I (B :: A :: Γ) l .reg} {m₁ m₂ m : Mode} {φ₁ φ₂ : Fx}
    {ε₁ ε₂ : 𝓔.E Γ} {ε : 𝓔.E (B :: A :: Γ)}
    (d₁ : Der Sg 𝓔 (.reg m₁ (.arr A Q₁ φ₁) r₁ P₁ ε₁))
    (d₂ : Der Sg 𝓔 (.reg m₂ (.arr B Q₂ φ₂) r₂ P₂ ε₂))
    (d : Der Sg 𝓔 (.reg m L.wk.wk r ((Q₁.wk.star (Q₂.ren Ren.wk.lift)).star F.wk.wk) ε))
    (hn₁ : 𝓔.pred .nb ε₁) (hn₂ : 𝓔.pred .nb ε₂) :
    EqReg L (.slet (.lam (.slet (.lam r) r₂.wk)) r₁)
      (.slet (.lam (.slet (.lam (r.ren Ren.swap)) r₁.wk)) r₂) ((P₁.star P₂).star F) :=
  Proofs.m8 hE hI hW1 hW2 hSg hAx h9 d₁ d₂ d hn₁ hn₂

end SSA.LocalOutcomes
