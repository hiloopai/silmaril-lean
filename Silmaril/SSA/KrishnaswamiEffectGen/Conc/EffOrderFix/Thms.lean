module

public import Silmaril.SSA.KrishnaswamiEffectGen.Conc.EffOrderFix.Defs
import Silmaril.Proofs.SSA.KrishnaswamiEffectGen.Conc.EffOrderFix

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EffOrderFix.lean
   Revision 85c8a51549491e30ec0193ed6b5333229ba071b8.
   See docs/ssa/ssa-v2/comparisons/krishnaswami-effect-gen.md. -/

/-! Partial and total feedback for effects on SC runs. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref
open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ}

variable {l k k' : S.LTy} {L : LTyR T.parts Γ l}

theorem _root_.SSA.Designated.SC.CEffLabR.fix (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a) (hDS : DetSeq T) (hDF : DetLoop T)
    {K : LTyR T.parts Γ k} {M : LTyR T.parts Γ k'}
    {s : CTm T Γ ξ l (.lab k)} {t : CTm T Γ ξ (.prod k k') (.lab k')} (hs : CEffLabR L s K)
    (ht : CEffLabR (.prod K M) t M) (hR : (scRuns T).ValidLab (.prod K M) t M) :
    CEffLabR L (.fix s t) M :=
  _root_.SSA.Designated.SC.CEffLabR.proof_eg_fix hE hI hW1 hL hDS hDF hs ht hR

theorem _root_.SSA.Designated.SC.CEffLabR.fixTotal (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a) (hDS : DetSeq T) (hDF : DetLoop T)
    {O : S.Ty} {K : LTyR T.parts Γ k} {M : LTyR T.parts (O :: Γ) k'}
    {s : CTm T Γ ξ l (.lab k)} {t : CTm T Γ ξ (.prod k k') (.lab k')}
    (ρ : T.parts.ty O → T.parts.ty O → Prop)
    (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n)) (hs : CEffLabR L s K)
    (ht : CEffLabR (.prod K.wk (M.lower ρ hρ)) t.wkG M)
    (hR : (scRuns T).ValidLab (.prod K.wk (M.lower ρ hρ)) t.wkG M) :
    CEffLabR L (.fix s t) M.ex :=
  _root_.SSA.Designated.SC.CEffLabR.proof_eg_fixTotal hE hI hW1 hL hDS hDF ρ hρ hs ht hR

end Ref

end SSA.Designated

namespace SSA.SC
export _root_.SSA.Designated.SC (DetLoop)
end SSA.SC

namespace SSA.SC.CEffLabR
export _root_.SSA.Designated.SC.CEffLabR (fix fixTotal)
end SSA.SC.CEffLabR
