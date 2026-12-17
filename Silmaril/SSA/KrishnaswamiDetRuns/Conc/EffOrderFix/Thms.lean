module

public import Silmaril.SSA.KrishnaswamiEffectGen.Thread.EffRLoop.Thms
public import Silmaril.SSA.KrishnaswamiDetRuns.Conc.EffOrderGen.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDetRuns.Conc.EffOrderFix

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EffOrderFix.lean
   Revision 4b3f8f5b7262073b5b7288ca9a6c4dc4423496b1. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.V4b3f8f5b.SC

open _root_.SSA.Designated _root_.SSA.Designated.Ref _root_.SSA.Designated.SC
open _root_.SSA.Ref (CRuleD16)
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ}

variable {l k k' : S.LTy} {L : LTyR T.parts Γ l}

/-- Close a label loop using run validity of its body and effects of both labels. -/
theorem CEffLabR.fix (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    {K : LTyR T.parts Γ k} {M : LTyR T.parts Γ k'}
    {s : CTm T Γ ξ l (.lab k)} {t : CTm T Γ ξ (.prod k k') (.lab k')} (hs : CEffLabR L s K)
    (ht : CEffLabR (.prod K M) t M) (hR : (scRuns T).ValidLab (.prod K M) t M) :
    CEffLabR L (.fix s t) M :=
  CEffLabR.proof_fix hE hI hW1 hL hs ht hR

/-- Hide the rank of a totally typed loop before applying the loop effect rule. -/
theorem CEffLabR.fixTotal (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    {O : S.Ty} {K : LTyR T.parts Γ k} {M : LTyR T.parts (O :: Γ) k'}
    {s : CTm T Γ ξ l (.lab k)} {t : CTm T Γ ξ (.prod k k') (.lab k')}
    (ρ : T.parts.ty O → T.parts.ty O → Prop)
    (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n)) (hs : CEffLabR L s K)
    (ht : CEffLabR (.prod K.wk (M.lower ρ hρ)) t.wkG M)
    (hR : (scRuns T).ValidLab (.prod K.wk (M.lower ρ hρ)) t.wkG M) :
    CEffLabR L (.fix s t) M.ex :=
  CEffLabR.proof_fixTotal hE hI hW1 hL ρ hρ hs ht hR

end SSA.V4b3f8f5b.SC
