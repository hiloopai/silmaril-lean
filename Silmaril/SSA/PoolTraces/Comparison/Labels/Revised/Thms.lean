module

public import Silmaril.SSA.PoolTraces.Comparison.Labels.Revised.Defs
import Silmaril.Proofs.SSA.PoolTraces.Comparison.LabelsRev

/-! Pure comparison maps that retain names validate the label feedback rule with revised safety.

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

/-- An equality that has what `fix-unif` asks for every map has it for the maps that keep names. -/
theorem EqSemRev.Unif.unifN {E : EqSemRev T} (hU : E.Unif) : E.UnifN :=
  EqSemRev.Unif.proof_unifN hU

/-- **The equality of pools has what `fix-unif` asks, for the maps that keep the names of the states
of the invariant.**  It is `Pool.EquivRev.unif` at the machine of threads of the model. -/
theorem EqSemRev.pool_unifN (T : ThrModel I) (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a) :
    (EqSemRev.pool T hE hI hW1 hL).UnifN :=
  EqSemRev.proof_pool_unifN T hE hI hW1 hL

section Rules

variable {Γ : Ctx S} {l k m m' : S.LTy}

variable (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)
include hE hW1

/-- **The rule `fix-unif`**, of an equality with `EqSemRev.UnifN`, for a pure `h` that keeps the names
of `M`.  The proof is that of `CEqLabRev.fixUnif`. -/
theorem CEqLabRev.fixUnifN {E : EqSemRev T} (hU : E.UnifN) {L : LTyR T.parts Γ l}
    {K : LTyR T.parts Γ k} {M : LTyR T.parts Γ m} {M' : LTyR T.parts Γ m'}
    {s : CTm T Γ l (.lab k)} {h : CTm T Γ m' (.lab m)} {t : CTm T Γ (.prod k m) (.lab m)}
    {t' : CTm T Γ (.prod k m') (.lab m')} (hp : h.Pure) (hk : h.KeepsNames M)
    (hs : CValidLabRev L s K) (ht : CValidLabRev (.prod K M) t M)
    (ht' : CValidLabRev (.prod K M') t' M') (hh : CValidLabRev M' h M)
    (he : CEqLabRev E (.prod K M')
      (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup)))) (h.ssubst t') M) :
    CEqLabRev E L (.fix s t) (h.ssubst (.fix s t')) M :=
  CEqLabRev.proof_fixUnifN hE hW1 hU hp hk hs ht ht' hh he

/-- **The rule `fix-unif` holds of the equality of pools**, for a pure `h` that keeps the names of
`M`. -/
theorem CEqLabRev.fixUnif_pool (hI : I.mach.NoInvent) (hL : ∀ a, I.mach.LocalAct a)
    {L : LTyR T.parts Γ l} {K : LTyR T.parts Γ k} {M : LTyR T.parts Γ m}
    {M' : LTyR T.parts Γ m'} {s : CTm T Γ l (.lab k)} {h : CTm T Γ m' (.lab m)}
    {t : CTm T Γ (.prod k m) (.lab m)} {t' : CTm T Γ (.prod k m') (.lab m')} (hp : h.Pure)
    (hk : h.KeepsNames M) (hs : CValidLabRev L s K) (ht : CValidLabRev (.prod K M) t M)
    (ht' : CValidLabRev (.prod K M') t' M') (hh : CValidLabRev M' h M)
    (he : CEqLabRev (EqSemRev.pool T hE hI hW1 hL) (.prod K M')
      (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup)))) (h.ssubst t') M) :
    CEqLabRev (EqSemRev.pool T hE hI hW1 hL) L (.fix s t) (h.ssubst (.fix s t')) M :=
  CEqLabRev.proof_fixUnif_pool hE hW1 hI hL hp hk hs ht ht' hh he

end Rules

end Ref

end SSA
