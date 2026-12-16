module

public import Silmaril.SSA.Krishnaswami9BA.Conc.EffEx.Thms
public import Silmaril.SSA.KrishnaswamiGuarded.Conc.EffValid.Thms
import Silmaril.Proofs.SSA.KrishnaswamiGuarded.Conc.EffEx

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EffEx.lean
   Revision 899e2461a94d6d3108c5cbcc73d59fafacb5d69e. See docs/ssa/ssa-v2/krishnaswami-guarded.md. -/

@[expose] public section

namespace SSA.Guarded

open _root_.SSA.Ref

open SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I.toInterpretation} {Γ : Ctx S} {ξ : Comp Γ} {Es : EffSem I}
  {l k k' : S.LTy}
  {L : LTyR T.parts Γ l} {A : S.Ty}

/-- The postcondition of the effect clause is supported by the names of the environment. -/
theorem supports_postE (L : LTyR T.parts Γ l) (γ : I.env Γ) (o : Obs) (π : Pred) :
    Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) (postE L γ o π) :=
  proof_supports_postE L γ o π

theorem _root_.SSA.Guarded.SC.CEffLab.meet {M M' : LTyR T.parts Γ k} {t : CTm T Γ ξ l (.lab k)}
    (h : CEffLab Es L t M) (h' : CEffLab Es L t M') : CEffLab Es L t (M.meet M') :=
  _root_.SSA.Guarded.SC.CEffLab.proof_meet h h'

variable (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)

include hE hW1

/-- The rule `∃` for a region. -/
theorem _root_.SSA.Guarded.SC.CEffReg.ex {r : CTm T Γ ξ l .reg} {P : CAssn T (A :: Γ)} {δ : Fx}
    (h : CEffReg Es L.wk r.wkG P δ) : CEffReg Es L r P.ex δ :=
  _root_.SSA.Guarded.SC.CEffReg.proof_ex hE hW1 h

/-- The rule `∃` for a label term. -/
theorem _root_.SSA.Guarded.SC.CEffLab.ex {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts (A :: Γ) k}
    (h : CEffLab Es L.wk t.wkG M) : CEffLab Es L t M.ex :=
  _root_.SSA.Guarded.SC.CEffLab.proof_ex hE hW1 h

/-- The effect clause of `fix↓`. -/
theorem _root_.SSA.Guarded.SC.CEffLab.fixTotal {O : S.Ty} {K : LTyR T.parts Γ k}
    {M : LTyR T.parts (O :: Γ) k'}
    {s : CTm T Γ ξ l (.lab k)} {t : CTm T Γ ξ (.prod k k') (.lab k')}
    (ρ : T.parts.ty O → T.parts.ty O → Prop)
    (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n))
    (hs : CEffLab Es L s K) (ht : CEffLab Es (.prod K.wk (M.lower ρ hρ)) t.wkG M) :
    CEffLab Es L (.fix s t) M.ex :=
  _root_.SSA.Guarded.SC.CEffLab.proof_fixTotal hE hW1 ρ hρ hs ht

end Ref

end SSA.Guarded
