module

public import Silmaril.SSA.Refinement.Outer.Der.Defs
import Silmaril.SSA.Refinement.Guarded.Step.Thms
import Silmaril.SSA.Refinement.Outer.Det.Thms

/-!
# Induction with the original outer determinacy rule

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Interpreted

open _root_.SSA.Ref
open _root_.SSA.Interpreted.SC Nom SepAlg Refinement
open scoped Pointwise ProdAlg

namespace Ref.Guarded

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I.toInterpretation}

namespace Proofs

variable {Sg : Specs I.toInterpretation} {𝓔 : CEffAlg T} {Ax : CAx T}
  {j : CJudg T 𝓔}

theorem originalDet (h : DerDet Sg 𝓔 Ax j) : CDer Sg 𝓔 Ax j := by
  induction h with
  | guarded h => exact h.original
  | next _ step _ ih => exact ((step.mono (fun i hi => (ih i hi).toOn)).toOn trivial).toCDer

theorem soundDet (H : Conditions I) (inputs : Inputs Sg 𝓔 Ax) (h : DerDet Sg 𝓔 Ax j) :
    j.Sem (fun _ => H.outer T) H.eff := by
  induction h with
  | guarded h => exact h.sound H inputs
  | next hc hs _ ih =>
    rcases hc with ok | ⟨_, rfl⟩
    · exact step_sound H inputs ok (hs.mono ih)
    · cases hs.mono ih with
      | det ht nb ht' det' nb' eq =>
        exact detSound H ht.1 ht.2 (𝓔.has_fx.2 nb) ht'.1 ht'.2
          (𝓔.has_fx.2 det') (𝓔.has_fx.2 nb') eq

end Proofs

end Ref.Guarded

end SSA.Interpreted
