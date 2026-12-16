module

public import Silmaril.SSA.Krishnaswami9BA.Thread.PoolUnifEq.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqUnif.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Thread.PoolLoopCong7.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDesignations.Thread.PoolUnifEq

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolUnifEq.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}

/-- **The equality of pools has what `fix-unif` asks, for the maps that keep the names of the states
of the invariant.**  It is `Pool.Equiv.unif` at the machine of threads of the model. -/
theorem _root_.SSA.Designated.SC.EqSem.pool_unifN (T : ThrModel I.toInterpretation 𝒩) (hE : I.mach.Equivariant)
    (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a) :
    (EqSem.pool T hE hI hW1 hL).UnifN :=
  _root_.SSA.Designated.SC.EqSem.proof_pool_unifN T hE hI hW1 hL

/-! ### The condition on the label term of the rule -/

section Rules

variable {Γ : Ctx S} {ξ : Comp Γ} {l k m m' : S.LTy}

/-- A label term keeps the names of an `M` whose parts have the names of their exits. -/
theorem CTm.keepsNames_of_part {h : CTm T Γ ξ m' (.lab m)} {M : LTyR T.parts Γ m}
    (hM : ∀ (γ : I.env Γ) (e : I.lab m), ∀ q ∈ M.at γ e,
      supp (𝔸 := 𝔸) e ⊆ supp γ ∪ supp q.1) :
    h.KeepsNames M :=
  CTm.proof_keepsNames_of_part hM

/-- A pure label term with a pure left inverse keeps the names of every `M`. -/
theorem CTm.keepsNames_of_leftInverse {h : CTm T Γ ξ m' (.lab m)} {κ : CTm T Γ ξ m (.lab m')}
    (hκ : κ.Pure) (hinv : ∀ (γ : I.env Γ) (e : I.lab m), (h.ssubst κ).den γ e = Tree.ret e)
    (M : LTyR T.parts Γ m) : h.KeepsNames M :=
  CTm.proof_keepsNames_of_leftInverse hκ hinv M

variable (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)

include hE hW1

/-- **The rule `fix-unif` holds of the equality of pools**, for a pure `h` that keeps the names of
`M`. -/
theorem _root_.SSA.Designated.SC.CEqLab.fixUnif_pool (hI : I.mach.NoInvent) (hL : ∀ a, I.mach.LocalAct a)
    {L : LTyR T.parts Γ l} {K : LTyR T.parts Γ k} {M : LTyR T.parts Γ m}
    {M' : LTyR T.parts Γ m'} {s : CTm T Γ ξ l (.lab k)} {h : CTm T Γ ξ m' (.lab m)}
    {t : CTm T Γ ξ (.prod k m) (.lab m)} {t' : CTm T Γ ξ (.prod k m') (.lab m')} (hp : h.Pure)
    (hk : h.KeepsNames M) (hs : CValidLab L s K) (ht : CValidLab (.prod K M) t M)
    (ht' : CValidLab (.prod K M') t' M') (hh : CValidLab M' h M)
    (he : CEqLab (EqSem.pool T hE hI hW1 hL) (.prod K M')
      (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup)))) (h.ssubst t') M) :
    CEqLab (EqSem.pool T hE hI hW1 hL) L (.fix s t) (h.ssubst (.fix s t')) M :=
  CEqLab.fixUnifN hE hW1 (EqSem.pool_unifN T hE hI hW1 hL) hp hk hs ht ht' hh he

end Rules

end Ref

end SSA.Designated
