module

public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolUnifEq.Thms
public import Silmaril.SSA.Krishnaswami9BA.Thread.PoolLoopCong7.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.EqUnif.Thms
import Silmaril.Proofs.SSA.Krishnaswami9BA.Thread.PoolUnifEq

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolUnifEq.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I}

/-! ### The condition on the label term of the rule -/

section Rules

variable {Γ : Ctx S} {ξ : Comp Γ} {l k m m' : S.LTy}

/-- A label term keeps the names of an `M` whose parts have the names of their exits. -/
theorem CTm9BA.keepsNames_of_part {h : CTm9BA T Γ ξ m' (.lab m)} {M : LTyRD16 T.parts Γ m}
    (hM : ∀ (γ : I.env Γ) (e : I.lab m), ∀ q ∈ M.at γ e,
      supp (𝔸 := 𝔸) e ⊆ supp γ ∪ supp q.1) :
    h.KeepsNames M :=
  CTm9BA.proof_keepsNames_of_part hM

/-- A pure label term with a pure left inverse keeps the names of every `M`. -/
theorem CTm9BA.keepsNames_of_leftInverse {h : CTm9BA T Γ ξ m' (.lab m)} {κ : CTm9BA T Γ ξ m (.lab m')}
    (hκ : κ.Pure) (hinv : ∀ (γ : I.env Γ) (e : I.lab m), (h.ssubst κ).den γ e = Tree.ret e)
    (M : LTyRD16 T.parts Γ m) : h.KeepsNames M :=
  CTm9BA.proof_keepsNames_of_leftInverse hκ hinv M

variable (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)

include hE hW1

/-- **The rule `fix-unif` holds of the equality of pools**, for a pure `h` that keeps the names of
`M`. -/
theorem CEqLab9BA.fixUnif_pool (hI : I.mach.NoInvent) (hL : ∀ a, I.mach.LocalAct a)
    {L : LTyRD16 T.parts Γ l} {K : LTyRD16 T.parts Γ k} {M : LTyRD16 T.parts Γ m}
    {M' : LTyRD16 T.parts Γ m'} {s : CTm9BA T Γ ξ l (.lab k)} {h : CTm9BA T Γ ξ m' (.lab m)}
    {t : CTm9BA T Γ ξ (.prod k m) (.lab m)} {t' : CTm9BA T Γ ξ (.prod k m') (.lab m')} (hp : h.Pure)
    (hk : h.KeepsNames M) (hs : CValidLab9BA L s K) (ht : CValidLab9BA (.prod K M) t M)
    (ht' : CValidLab9BA (.prod K M') t' M') (hh : CValidLab9BA M' h M)
    (he : CEqLab9BA (EqSemD16.pool T hE hI hW1 hL) (.prod K M')
      (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup)))) (h.ssubst t') M) :
    CEqLab9BA (EqSemD16.pool T hE hI hW1 hL) L (.fix s t) (h.ssubst (.fix s t')) M :=
  CEqLab9BA.fixUnifN hE hW1 (EqSemD16.pool_unifN T hE hI hW1 hL) hp hk hs ht ht' hh he

end Rules

end Ref

end SSA
