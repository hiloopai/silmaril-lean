module

public import Silmaril.SSA.Krishnaswami.Conc.Sound.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Conc.Sound

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/Sound.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {𝓔 : CEffAlg T}

/-- A judgement that has its meaning is valid: the two sides of an equation are valid. -/
theorem CJudg.Sem.valid {E : Bool → EqSem T} {Es : EffSem I} {j : CJudg T 𝓔} (h : j.Sem E Es) :
    j.Valid Es :=
  CJudg.Sem.proof_valid h

variable {Sg : Specs I} {Ax : CAx T}

/-- **(T1), (T2)**: a judgement derivable with the rules `R` has its meaning.  A typing is valid, in
its mode.  An equation with the flag `b` holds of `E b`.  Where `R` has the rule `law`, each `E b`
satisfies the laws at `b`.  Where `R` has a rule `eq-effect`, `E false` keeps the predicates of
effects. -/
theorem CDerOn.sound (E : Bool → EqSem T) {Es : EffSem I} {R : CRule → Prop}
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hW2 : NomSepAlg.W2 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (hG : EffGens Es Sg 𝓔)
    (hLaw : R .law → ∀ b, (E b).Sat Es 𝓔 Ax b)
    (hK : R .eqEffectReg ∨ R .eqEffectLab → (E false).KeepsEff Es) {j : CJudg T 𝓔}
    (h : CDerOn Sg 𝓔 Ax R j) : j.Sem E Es :=
  CDerOn.proof_sound E hE hI hW1 hW2 hL hSg hG hLaw hK h

section Corollaries

variable {Es : EffSem I} (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
  (hW1 : NomSepAlg.W1 𝔸 W) (hW2 : NomSepAlg.W2 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (hG : EffGens Es Sg 𝓔)

include hE hI hW1 hW2 hL hSg hG

/-- **(T1), without `eq-effect`**: a judgement derivable without the rules `eq-effect` is valid, with
no hypothesis on equality.  A typing is safe in its mode and has the predicates of its effect.
The two sides of an equation are valid. -/
theorem CDerOn.valid {R : CRule → Prop} (hR : ¬ R .eqEffectReg) (hR' : ¬ R .eqEffectLab)
    {j : CJudg T 𝓔} (h : CDerOn Sg 𝓔 Ax R j) : j.Valid Es :=
  (CDerOn.sound (fun _ => EqSem.ofSafe T hE hW1) hE hI hW1 hW2 hL hSg hG
    (fun _ b => EqSem.ofSafe_sat hE hW1 Es b) (fun h => (h.elim hR hR').elim) h).valid

/-- **(T1), (T2)**, for all the rules: a derivable judgement has its meaning, if each `E b` satisfies
the laws at `b` and `E false` keeps the predicates of effects. -/
theorem CDer.sound (E : Bool → EqSem T) (hLaw : ∀ b, (E b).Sat Es 𝓔 Ax b)
    (hK : (E false).KeepsEff Es) {j : CJudg T 𝓔} (h : CDer Sg 𝓔 Ax j) : j.Sem E Es :=
  CDer.proof_sound hE hI hW1 hW2 hL hSg hG E hLaw hK h

/-- A derivable judgement has its meaning, for an equality `E₀` that satisfies the laws that are not
laws of threads and keeps the predicates of effects, and "both sides are safe" at the flag `true`. -/
theorem CDer.sound_inner (E₀ : EqSem T) (hLaw : E₀.Sat Es 𝓔 Ax false) (hK : E₀.KeepsEff Es)
    {j : CJudg T 𝓔} (h : CDer Sg 𝓔 Ax j) :
    j.Sem (E₀.pick (EqSem.ofSafe T hE hW1)) Es :=
  CDer.proof_sound_inner hE hI hW1 hW2 hL hSg hG E₀ hLaw hK h

/-- **(T1), with `eq-effect`**: a derivable judgement is valid, if there is an equality of thread
trees that satisfies the laws that are not laws of threads and keeps the predicates of effects. -/
theorem CDer.valid (E₀ : EqSem T) (hLaw : E₀.Sat Es 𝓔 Ax false) (hK : E₀.KeepsEff Es)
    {j : CJudg T 𝓔} (h : CDer Sg 𝓔 Ax j) : j.Valid Es :=
  (CDer.sound_inner hE hI hW1 hW2 hL hSg hG E₀ hLaw hK h).valid

end Corollaries

end Ref

end SSA
