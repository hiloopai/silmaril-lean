module

public import Silmaril.SSA.Refinement.Guarded.Defs
import Silmaril.Proofs.SSA.Refinement.Guarded.Step

/-!
# Induction over guarded SC derivations

**Neel Krishnaswami**, *ssa-v2*, concurrent refinement §§4.3, 4.12 at
`865fa836e3bbe72b85a7368a80407a1c2f2f4c3c`. See `NOTICES/KrishnaswamiSSA`.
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

theorem original (h : Der Sg 𝓔 Ax j) : CDer Sg 𝓔 Ax j := by
  induction h with
  | base _ h => exact h
  | inner h => exact CEq.thr h
  | next _ step _ ih =>
    have hs := step.mono (fun i hi => (ih i hi).toOn)
    exact (hs.toOn trivial).toCDer

variable (H : Conditions I) (inputs : Inputs Sg 𝓔 Ax)

include inputs in
theorem base (flag : j.flag = false) (h : CDer Sg 𝓔 Ax j) :
    j.Sem (fun _ => H.outer T) H.eff := by
  have facts := CDer.sound_inner H.equivariant H.noInvent H.support H.localAct inputs.specs
    (EffGens.std H.equivariant H.noInvent H.support H.localAct inputs.specs 𝓔 inputs.actions)
    (H.inner T) (sat_ofTEq_inner H.equivariant H.noInvent H.support H.localAct inputs.typed)
    (keepsEff_ofTEq H.equivariant H.noInvent H.support H.localAct)
    (EqSem.ofTEq_detSound H.equivariant H.noInvent H.support H.localAct)
    (EqSem.ofTEq_unif H.equivariant H.noInvent H.support) h
  cases j with
  | reg => exact facts
  | lab => exact facts
  | eqReg b L x y P =>
    change b = false at flag
    subst b
    exact Guarded.of_inner H (j := .reg L x y P) facts
  | eqLab b L x y M =>
    change b = false at flag
    subst b
    exact Guarded.of_inner H (j := .lab L x y M) facts

include inputs in
theorem sound (h : Der Sg 𝓔 Ax j) : j.Sem (fun _ => H.outer T) H.eff := by
  induction h with
  | base flag h => exact base H inputs flag h
  | @inner e h =>
    cases e <;> exact base H inputs (j := CEqJ.judg false _) rfl h
  | next hc hs _ ih => exact step H inputs hc (hs.mono ih)

theorem embed {R : Bool → CRuleD16 → Prop}
    (law : ¬ R true .law) (det : ¬ R true .det) (unif : ¬ R true .fixUnif)
    (h : CDerOn Sg 𝓔 Ax R j) : Der Sg 𝓔 Ax j := by
  refine CDerOn.induction_step (motive := Der Sg 𝓔 Ax) ?_ h
  intro c i hc hs
  cases hf : i.flag with
  | false => exact .base hf ((hs.mono (fun _ hi => hi.1)).toOn hc).toCDer
  | true =>
    rw [hf] at hc
    exact .next ⟨hf, fun h => det (h ▸ hc), fun h => unif (h ▸ hc),
      fun h => (law (h ▸ hc)).elim⟩ hs fun _ hi => hi.2

end Proofs

end Ref.Guarded

end SSA.Interpreted
