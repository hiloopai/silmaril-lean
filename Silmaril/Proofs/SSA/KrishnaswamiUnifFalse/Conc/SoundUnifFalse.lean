module

public import Silmaril.SSA.KrishnaswamiRunTriples.Conc.EqTEqPoolR.Thms
public import Silmaril.SSA.KrishnaswamiSoundRuns.Conc.SoundRunsOrder.Defs

/-!
[**Neel Krishnaswami**](../../../../../NOTICES/KrishnaswamiSSA/README.md), *ssa-v2*,
`lean/SSA/SC/Conc/SoundUnifFalse.lean`
at `c89fc0e23c4af994033f7f6d3bb2d546cc6bde33`, with Claude Opus 5.5.
The historical Silmaril spelling of the source pool is `EqSem.poolR`.
-/

public section

namespace SSA.Vc89fc0e2.Ref

open Designated Designated.Ref Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg 𝔸 W] {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}

theorem Proofs.CEqJ.holdsRuns_pool_of_holds_pool (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a) {j : CEqJ T}
    (h : j.Holds (EqSem.poolR T hE hI hW1 hL)) : j.HoldsRuns (EqSemRuns.pool T hE hI hW1 hL) := by
  cases j with
  | reg L r r' P =>
    intro γ q hq D hD hqD
    obtain ⟨h1, h2, h3⟩ := h γ q hq D hD hqD
    exact ⟨Machine.SafeDRev.validRuns (fun _ _ hh => monotone_namesPost _ hh)
        (fun _ _ _ => subset_rfl) h1,
      Machine.SafeDRev.validRuns (fun _ _ hh => monotone_namesPost _ hh) (fun _ _ _ => subset_rfl) h2,
      h3⟩
  | lab L t t' M =>
    intro γ e q hq D hD hqD
    obtain ⟨h1, h2, h3⟩ := h γ e q hq D hD hqD
    exact ⟨Machine.SafeDRev.validRuns (fun _ _ hh => monotone_namesPost _ hh)
        (fun _ _ _ => subset_rfl) h1,
      Machine.SafeDRev.validRuns (fun _ _ hh => monotone_namesPost _ hh) (fun _ _ _ => subset_rfl) h2,
      h3⟩

end SSA.Vc89fc0e2.Ref
