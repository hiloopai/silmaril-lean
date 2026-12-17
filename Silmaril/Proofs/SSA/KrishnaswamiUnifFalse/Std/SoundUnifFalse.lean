module

public import Silmaril.SSA.KrishnaswamiUnifFalse.Conc.SoundUnifFalse.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Std.EqTEqEff.Thms
public import Silmaril.SSA.KrishnaswamiSoundRuns.Std.SoundRunsOrder.Defs

/-!
[**Neel Krishnaswami**](../../../../../NOTICES/KrishnaswamiSSA/README.md), *ssa-v2*,
`lean/SSA/SC/Std/SoundUnifFalse.lean`
at `c89fc0e23c4af994033f7f6d3bb2d546cc6bde33`, with Claude Opus 5.5.
The unflagged rule starts from equality at a type.
-/

public section

namespace SSA.Vc89fc0e2.SC.Std

open Designated Designated.Ref Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg
open Designated.SC.Std
open SSA.Std (sigD16 equivariantD16 noInventD16 localActD16)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

theorem Proofs.CEqLab.fixUnif_teq_runs {Γ : Ctx sigD16} {ξ : Comp Γ} {l k m m' : sigD16.LTy}
    {L : LTyR (thr 𝔸).parts Γ l} {K : LTyR (thr 𝔸).parts Γ k}
    {M : LTyR (thr 𝔸).parts Γ m} {M' : LTyR (thr 𝔸).parts Γ m'}
    {s : CTm (thr 𝔸) Γ ξ l (.lab k)} {h : CTm (thr 𝔸) Γ ξ m' (.lab m)}
    {t : CTm (thr 𝔸) Γ ξ (.prod k m) (.lab m)} {t' : CTm (thr 𝔸) Γ ξ (.prod k m') (.lab m')}
    (hp : h.Pure) (hs : CValidLab L s K) (ht : CValidLab (.prod K M) t M)
    (ht' : CValidLab (.prod K M') t' M') (hh : CValidLab M' h M)
    (he : CEqLab (teqEq 𝔸) (.prod K M')
      (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup)))) (h.ssubst t') M) :
    CEqLabRuns (poolEqRuns 𝔸) L (.fix s t) (h.ssubst (.fix s t')) M :=
  Ref.CEqJ.holdsRuns_pool_of_holds_pool equivariantD16 noInventD16 Heap.w1 localActD16
    (j := .lab L (.fix s t) (h.ssubst (.fix s t')) M)
    (Designated.Ref.CEqJ.holds_poolR_of_teq equivariantD16 noInventD16 Heap.w1 not_blocked localActD16
      (j := .lab L (.fix s t) (h.ssubst (.fix s t')) M)
      (CEqLab.fixUnif equivariantD16 Heap.w1 unif_teqEq hp hs ht ht' hh he))

end SSA.Vc89fc0e2.SC.Std
