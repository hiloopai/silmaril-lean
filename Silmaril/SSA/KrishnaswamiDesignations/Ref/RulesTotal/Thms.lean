module

public import Silmaril.SSA.KrishnaswamiDesignations.Ref.RulesTotal.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDesignations.Ref.RulesTotal

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Ref/RulesTotal.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom SepAlg

open scoped Pointwise

namespace Ref

-- `I♭` is the interpretation of a model `I` with a machine (`I.toInterpretation`).
local postfix:max "♭" => Model.toInterpretation

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {W : Type} [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {Γ : Ctx S}

namespace LTyR

theorem at_lower {O : S.Ty} (ρ : I.ty O → I.ty O → Prop)
    (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n)) : {k : S.LTy} →
    (L : LTyR I (O :: Γ) k) → (γ : I.env Γ) → (n : I.ty O) → (e : I.lab k) →
    (L.lower ρ hρ).at (γ, n) e = {w | ∃ m, ρ m n ∧ w ∈ L.at (γ, m) e} :=
  @proof_at_lower 𝔸 _ _ S 𝒟 W _ I Γ O ρ hρ

theorem fx_lower {O : S.Ty} (ρ : I.ty O → I.ty O → Prop)
    (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n)) : {k : S.LTy} →
    (L : LTyR I (O :: Γ) k) → (L.lower ρ hρ).fx = L.fx :=
  @proof_fx_lower 𝔸 _ _ S 𝒟 W _ I Γ O ρ hρ

theorem post_lower {O : S.Ty} (ρ : I.ty O → I.ty O → Prop)
    (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n)) {k : S.LTy}
    (L : LTyR I (O :: Γ) k) (γ : I.env Γ) (n : I.ty O) :
    (L.lower ρ hρ).post (γ, n) = {p | ∃ m, ρ m n ∧ p ∈ L.post (γ, m)} :=
  proof_post_lower ρ hρ L γ n

theorem post_ex {A : S.Ty} {k : S.LTy} (L : LTyR I (A :: Γ) k) (γ : I.env Γ) :
    L.ex.post γ = {p | ∃ a : I.ty A, p ∈ L.post (γ, a)} :=
  proof_post_ex L γ

end LTyR

variable {I : Model 𝔸 𝒟 W}

section

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)

include hE hI hW1

variable {l k k' : S.LTy} {L : LTyR I♭ Γ l}

/-- fix↓.  The effects of `M` do not depend on the variant: an `Fx` cannot. -/
theorem ValidLab.fixTotal {O : S.Ty} {K : LTyR I♭ Γ k} {M : LTyR I♭ (O :: Γ) k'}
    {s : RTm I♭ Γ l (.lab k)} {t : RTm I♭ Γ (.prod k k') (.lab k')}
    (ρ : I.ty O → I.ty O → Prop) (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n))
    (hwf : WellFounded ρ) (hs : ValidLab .tot L s K)
    (ht : ValidLab .tot (.prod K.wk (M.lower ρ hρ)) t.wk M) :
    ValidLab .tot L (.fix s t) M.ex :=
  ValidLab.proof_fixTotal hE hI hW1 ρ hρ hwf hs ht

end

section

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hW2 : NomSepAlg.W2 𝔸 W)

include hE hI hW1 hW2

variable {ε : Fx} {l : S.LTy} {L : LTyR I♭ Γ l}

/-- inhale↓ -/
theorem ValidReg.inhaleTotal {A : S.Ty} {P : Assn I♭ (A :: Γ)} {F : Assn I♭ Γ}
    {r : RTm I♭ (A :: Γ) l .reg} (hav : P.Avail) (hr : ValidReg .tot L.wk r (P.star F.wk) ε) :
    ValidReg .tot L (.inhale A P r) F (Fx.none.both ε) :=
  ValidReg.proof_inhaleTotal hE hI hW1 hW2 hav hr

/-- refill↓ -/
theorem ValidReg.refillTotal {A B : S.Ty} {P : Assn I♭ (A :: Γ)} {Q : Assn I♭ (B :: A :: Γ)}
    {F : Assn I♭ Γ} {r : RTm I♭ (B :: A :: Γ) l .reg} (e : Tm S .pure Γ A)
    (hdet : ∀ γ, (P.fam γ).Determinate) (hroom : Assn.Room P Q)
    (hr : ValidReg .tot L.wk.wk r ((Q.star F.wk.wk).and (Assn.eqTop e).wk) ε) :
    ValidReg .tot L (.exhale A P (.inhale B Q r)) ((P.subst e).star F)
      (Fx.detNb.both (Fx.none.both ε)) :=
  ValidReg.proof_refillTotal hE hI hW1 hW2 e hdet hroom hr

/-- new-inhale↓, for one name. -/
theorem ValidReg.newInhaleTotal {A : S.Ty} {P : Assn I♭ (A :: .base I.loc :: Γ)} {F : Assn I♭ Γ}
    {r : RTm I♭ (A :: .base I.loc :: Γ) l .reg} (hav : Assn.AvailNu P)
    (hr : ValidReg .tot L.wk.wk r
      ((P.star F.wk.wk).and (Assn.fresh (Γ := Γ) (A := .base I.loc)).wk) ε) :
    ValidReg .tot L (.new (.inhale A P r)) F (Fx.detNb.both (Fx.none.both ε)) :=
  ValidReg.proof_newInhaleTotal hE hI hW1 hW2 hav hr

end

end Ref

end SSA.Designated
