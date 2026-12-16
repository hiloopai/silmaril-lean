module

public import Silmaril.SSA.PoolTraces.Comparison.Labels.Defs
import Silmaril.Proofs.SSA.PoolTraces.Comparison.Labels

/-! Pure comparison maps that retain names validate the label feedback rule with pinned safety.

Adapted from **Neel Krishnaswami**, *ssa-v2*,
`lean/SSA/Thread/PoolUnifEq.lean` at
`8d5fdbb09a099ed47c9c1ea9c8b8d451248764c4`. See `docs/projects/ssa-pool-comparison.md`. -/

public section

namespace SSA

open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I}

/-- **The equality of pools has what `fix-unif` asks, for the maps that keep the names of the states
of the invariant.**  It is `Pool.Equiv.unif` at the machine of threads of the model. -/
theorem EqSem.pool_unifN (T : ThrModel I) (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a) :
    (EqSem.pool T hE hI hW1 hL).UnifN :=
  EqSem.proof_pool_unifN T hE hI hW1 hL

section Rules

variable {Γ : Ctx S} {l k m m' : S.LTy}

/-- A label term keeps the names of an `M` whose parts have the names of their exits. -/
theorem CTm.keepsNames_of_part {h : CTm T Γ m' (.lab m)} {M : LTyR T.parts Γ m}
    (hM : ∀ (γ : I.env Γ) (e : I.lab m), ∀ q ∈ M.at γ e,
      supp (𝔸 := 𝔸) e ⊆ supp γ ∪ supp q.1) :
    h.KeepsNames M :=
  CTm.proof_keepsNames_of_part hM

/-- A pure label term with a pure left inverse keeps the names of every `M`. -/
theorem CTm.keepsNames_of_leftInverse {h : CTm T Γ m' (.lab m)} {κ : CTm T Γ m (.lab m')}
    (hκ : κ.Pure) (hinv : ∀ (γ : I.env Γ) (e : I.lab m), (h.ssubst κ).den γ e = Tree.ret e)
    (M : LTyR T.parts Γ m) : h.KeepsNames M :=
  CTm.proof_keepsNames_of_leftInverse hκ hinv M

variable (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)
include hE hW1

/-- **The rule `fix-unif`**, of an equality with `EqSem.UnifN`, for a pure `h` that keeps the names
of `M`.  The comparison is at the invariant of the first loop. -/
theorem CEqLab.fixUnifN {E : EqSem T} (hU : E.UnifN) {L : LTyR T.parts Γ l}
    {K : LTyR T.parts Γ k} {M : LTyR T.parts Γ m} {M' : LTyR T.parts Γ m'}
    {s : CTm T Γ l (.lab k)} {h : CTm T Γ m' (.lab m)} {t : CTm T Γ (.prod k m) (.lab m)}
    {t' : CTm T Γ (.prod k m') (.lab m')} (hp : h.Pure) (hk : h.KeepsNames M)
    (hs : CValidLab L s K) (ht : CValidLab (.prod K M) t M)
    (ht' : CValidLab (.prod K M') t' M') (hh : CValidLab M' h M)
    (he : CEqLab E (.prod K M')
      (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup)))) (h.ssubst t') M) :
    CEqLab E L (.fix s t) (h.ssubst (.fix s t')) M :=
  CEqLab.proof_fixUnifN hE hW1 hU hp hk hs ht ht' hh he

/-- **The rule `fix-unif` holds of the equality of pools**, for a pure `h` that keeps the names of
`M`. -/
theorem CEqLab.fixUnif_pool (hI : I.mach.NoInvent) (hL : ∀ a, I.mach.LocalAct a)
    {L : LTyR T.parts Γ l} {K : LTyR T.parts Γ k} {M : LTyR T.parts Γ m}
    {M' : LTyR T.parts Γ m'} {s : CTm T Γ l (.lab k)} {h : CTm T Γ m' (.lab m)}
    {t : CTm T Γ (.prod k m) (.lab m)} {t' : CTm T Γ (.prod k m') (.lab m')} (hp : h.Pure)
    (hk : h.KeepsNames M) (hs : CValidLab L s K) (ht : CValidLab (.prod K M) t M)
    (ht' : CValidLab (.prod K M') t' M') (hh : CValidLab M' h M)
    (he : CEqLab (EqSem.pool T hE hI hW1 hL) (.prod K M')
      (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup)))) (h.ssubst t') M) :
    CEqLab (EqSem.pool T hE hI hW1 hL) L (.fix s t) (h.ssubst (.fix s t')) M :=
  CEqLab.proof_fixUnif_pool hE hW1 hI hL hp hk hs ht ht' hh he

end Rules

end Ref

end SSA
