module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.EffEx.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.EffValid.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.Ren.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Ref.RulesTotal.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Conc.EffEx

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EffEx.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ : Ctx S} {Es : EffSemD16 I} {l k k' : S.LTy}
  {L : LTyRD16 T.parts Γ l} {A : S.Ty}

/-- The postcondition of the effect clause is supported by the names of the environment. -/
theorem supports_postED16 (L : LTyRD16 T.parts Γ l) (γ : I.env Γ) (o : Obs) (π : Pred) :
    Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) (postED16 L γ o π) :=
  proof_supports_postED16 L γ o π

theorem CEffLabD16.meet {M M' : LTyRD16 T.parts Γ k} {t : CTmD16 T Γ l (.lab k)}
    (h : CEffLabD16 Es L t M) (h' : CEffLabD16 Es L t M') : CEffLabD16 Es L t (M.meet M') :=
  CEffLabD16.proof_meet h h'

variable (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)

include hE hW1

/-- The rule `∃` for a region. -/
theorem CEffRegD16.ex {r : CTmD16 T Γ l .reg} {P : CAssnD16 T (A :: Γ)} {δ : Fx}
    (h : CEffRegD16 Es L.wk r.wk P δ) : CEffRegD16 Es L r P.ex δ :=
  CEffRegD16.proof_ex hE hW1 h

/-- The rule `∃` for a label term. -/
theorem CEffLabD16.ex {t : CTmD16 T Γ l (.lab k)} {M : LTyRD16 T.parts (A :: Γ) k}
    (h : CEffLabD16 Es L.wk t.wk M) : CEffLabD16 Es L t M.ex :=
  CEffLabD16.proof_ex hE hW1 h

/-- The effect clause of `fix↓`. -/
theorem CEffLabD16.fixTotal {O : S.Ty} {K : LTyRD16 T.parts Γ k} {M : LTyRD16 T.parts (O :: Γ) k'}
    {s : CTmD16 T Γ l (.lab k)} {t : CTmD16 T Γ (.prod k k') (.lab k')}
    (ρ : T.parts.ty O → T.parts.ty O → Prop)
    (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n))
    (hs : CEffLabD16 Es L s K) (ht : CEffLabD16 Es (.prod K.wk (M.lower ρ hρ)) t.wk M) :
    CEffLabD16 Es L (.fix s t) M.ex :=
  CEffLabD16.proof_fixTotal hE hW1 ρ hρ hs ht

end Ref

end SSA
