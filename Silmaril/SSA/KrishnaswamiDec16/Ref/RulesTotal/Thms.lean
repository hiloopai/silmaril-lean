module

public import Silmaril.SSA.KrishnaswamiDec16.Ref.RulesTotal.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Ref.RulesTotal

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ref/RulesTotal.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {Γ : Ctx S}

namespace LTyRD16

theorem at_lower {O : S.Ty} (ρ : I.ty O → I.ty O → Prop)
    (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n)) : {k : S.LTy} →
    (L : LTyRD16 I (O :: Γ) k) → (γ : I.env Γ) → (n : I.ty O) → (e : I.lab k) →
    (L.lower ρ hρ).at (γ, n) e = {w | ∃ m, ρ m n ∧ w ∈ L.at (γ, m) e} :=
  @proof_at_lower 𝔸 _ _ S W _ I Γ O ρ hρ

theorem fx_lower {O : S.Ty} (ρ : I.ty O → I.ty O → Prop)
    (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n)) : {k : S.LTy} →
    (L : LTyRD16 I (O :: Γ) k) → (L.lower ρ hρ).fx = L.fx :=
  @proof_fx_lower 𝔸 _ _ S W _ I Γ O ρ hρ

theorem post_lower {O : S.Ty} (ρ : I.ty O → I.ty O → Prop)
    (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n)) {k : S.LTy}
    (L : LTyRD16 I (O :: Γ) k) (γ : I.env Γ) (n : I.ty O) :
    (L.lower ρ hρ).post (γ, n) = {p | ∃ m, ρ m n ∧ p ∈ L.post (γ, m)} :=
  proof_post_lower ρ hρ L γ n

theorem post_ex {A : S.Ty} {k : S.LTy} (L : LTyRD16 I (A :: Γ) k) (γ : I.env Γ) :
    L.ex.post γ = {p | ∃ a : I.ty A, p ∈ L.post (γ, a)} :=
  proof_post_ex L γ

end LTyRD16

section

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)

include hE hI hW1

variable {l k k' : S.LTy} {L : LTyRD16 I Γ l}

/-- fix↓.  The effects of `M` do not depend on the variant: an `Fx` cannot. -/
theorem ValidLabD16.fixTotal {O : S.Ty} {K : LTyRD16 I Γ k} {M : LTyRD16 I (O :: Γ) k'}
    {s : RTmD16 I Γ l (.lab k)} {t : RTmD16 I Γ (.prod k k') (.lab k')}
    (ρ : I.ty O → I.ty O → Prop) (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n))
    (hwf : WellFounded ρ) (hs : ValidLabD16 .tot L s K)
    (ht : ValidLabD16 .tot (.prod K.wk (M.lower ρ hρ)) t.wk M) :
    ValidLabD16 .tot L (.fix s t) M.ex :=
  ValidLabD16.proof_fixTotal hE hI hW1 ρ hρ hwf hs ht

end

section

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hW2 : NomSepAlg.W2 𝔸 W)

include hE hI hW1 hW2

variable {ε : Fx} {l : S.LTy} {L : LTyRD16 I Γ l}

/-- inhale↓ -/
theorem ValidRegD16.inhaleTotal {A : S.Ty} {P : AssnD16 I (A :: Γ)} {F : AssnD16 I Γ}
    {r : RTmD16 I (A :: Γ) l .reg} (hav : P.Avail) (hr : ValidRegD16 .tot L.wk r (P.star F.wk) ε) :
    ValidRegD16 .tot L (.inhale A P r) F (Fx.none.both ε) :=
  ValidRegD16.proof_inhaleTotal hE hI hW1 hW2 hav hr

/-- refill↓ -/
theorem ValidRegD16.refillTotal {A B : S.Ty} {P : AssnD16 I (A :: Γ)} {Q : AssnD16 I (B :: A :: Γ)}
    {F : AssnD16 I Γ} {r : RTmD16 I (B :: A :: Γ) l .reg} (e : Tm S .pure Γ A)
    (hdet : ∀ γ, (P.fam γ).Determinate) (hroom : AssnD16.Room P Q)
    (hr : ValidRegD16 .tot L.wk.wk r ((Q.star F.wk.wk).and (AssnD16.eqTop e).wk) ε) :
    ValidRegD16 .tot L (.exhale A P (.inhale B Q r)) ((P.subst e).star F)
      (Fx.detNb.both (Fx.none.both ε)) :=
  ValidRegD16.proof_refillTotal hE hI hW1 hW2 e hdet hroom hr

/-- new-inhale↓, for one name. -/
theorem ValidRegD16.newInhaleTotal {A : S.Ty} {P : AssnD16 I (A :: .base I.loc :: Γ)} {F : AssnD16 I Γ}
    {r : RTmD16 I (A :: .base I.loc :: Γ) l .reg} (hav : AssnD16.AvailNu P)
    (hr : ValidRegD16 .tot L.wk.wk r
      ((P.star F.wk.wk).and (AssnD16.fresh (Γ := Γ) (A := .base I.loc)).wk) ε) :
    ValidRegD16 .tot L (.new (.inhale A P r)) F (Fx.detNb.both (Fx.none.both ε)) :=
  ValidRegD16.proof_newInhaleTotal hE hI hW1 hW2 hav hr

end

end Ref

end SSA
