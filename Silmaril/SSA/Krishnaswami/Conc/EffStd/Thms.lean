module

public import Silmaril.SSA.Krishnaswami.Conc.EffInst.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PsiOp.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Conc.EffStd

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EffStd.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The predicates of effects hold of the generators (notes/concurrent/proofs-laws.md, L3 (a))

* `EffGens.std`: in a model whose actions have their specifications, the predicates `Ψ_ro`, `Ψ_det`
  and `Ψ_nb` of the machine of threads hold of each generator, at a part of its precondition, as
  far as the effect algebra says: `ro` of an action only if it is read-only, `det` only if it is
  deterministic; `exhale` and `new` are not `ro`.
* `CDerOn.valid_std`, `CDer.valid_std`: **(T1)**, with the effect clause read by these predicates:
  without `eq-effect`, and for all the rules from an equality of thread trees that keeps them.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I}

/-- The predicates of effects of a model hold of its generators. -/
theorem EffGens.std (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a) {Sg : Specs I} (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (𝓔 : CEffAlg T) : EffGens (EffSem.std hE hI hW1 hL) Sg 𝓔 :=
  EffGens.proof_std hE hI hW1 hL hSg 𝓔

/-- **(T1), with the predicates of effects of the model, without `eq-effect`.**  A judgement
derivable without the rules `eq-effect` is safe, and it has the effect clause read by `Ψ_ro`, `Ψ_det`
and `Ψ_nb` of the machine of threads. -/
theorem CDerOn.valid_std {Sg : Specs I} (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hW2 : NomSepAlg.W2 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) {𝓔 : CEffAlg T} {Ax : CAx T} {R : CRule → Prop}
    (hR : ¬ R .eqEffectReg) (hR' : ¬ R .eqEffectLab) {j : CJudg T 𝓔}
    (h : CDerOn Sg 𝓔 Ax R j) : j.Valid (EffSem.std hE hI hW1 hL) :=
  CDerOn.valid hE hI hW1 hW2 hL hSg (EffGens.std hE hI hW1 hL hSg 𝓔) hR hR' h

/-- **(T1), with the predicates of effects of the model.**  A derivable judgement is safe, and it
has the effect clause read by `Ψ_ro`, `Ψ_det` and `Ψ_nb` of the machine of threads, if there is an
equality of thread trees that satisfies the laws that are not laws of threads and keeps these
predicates. -/
theorem CDer.valid_std {Sg : Specs I} (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hW2 : NomSepAlg.W2 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) {𝓔 : CEffAlg T} {Ax : CAx T} (E₀ : EqSem T)
    (hLaw : E₀.Sat (EffSem.std hE hI hW1 hL) 𝓔 Ax false)
    (hK : E₀.KeepsEff (EffSem.std hE hI hW1 hL)) {j : CJudg T 𝓔} (h : CDer Sg 𝓔 Ax j) :
    j.Valid (EffSem.std hE hI hW1 hL) :=
  CDer.valid hE hI hW1 hW2 hL hSg (EffGens.std hE hI hW1 hL hSg 𝓔) E₀ hLaw hK h

end Ref

end SSA
