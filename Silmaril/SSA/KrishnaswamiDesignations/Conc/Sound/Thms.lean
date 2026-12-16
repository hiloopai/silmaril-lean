module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.Sound.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDesignations.Conc.Sound

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/Sound.lean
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
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {𝓔 : CEffAlg T}

/-- A judgement that has its meaning is valid: the two sides of an equation are valid. -/
theorem CJudg.Sem.valid {E : Bool → EqSem T} {Es : EffSem I} {j : CJudg T 𝓔} (h : j.Sem E Es) :
    j.Valid Es :=
  CJudg.Sem.proof_valid h

variable {Sg : Specs I.toInterpretation} {Ax : CAx T}

/-- A judgement that has its meaning in a relation over SC is valid. -/
theorem CJudg.SemIn.valid {𝒮 : Safety.Moded T Sg} {E : Bool → EqSem T} {Es : EffSem I}
    {j : CJudg T 𝓔} (h : j.SemIn 𝒮 E Es) (hS : 𝒮.ToSC 𝓔) : j.Valid Es :=
  CJudg.SemIn.proof_valid h hS

/-- In the relation of SC the meaning of a judgement is `CJudg.Sem`. -/
theorem CJudg.semIn_sc (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) {E : Bool → EqSem T} {Es : EffSem I}
    {j : CJudg T 𝓔} : j.SemIn (scSafety hE hI hW1 hL hSg) E Es ↔ j.Sem E Es :=
  CJudg.proof_semIn_sc hE hI hW1 hL hSg

/-- **Soundness for a safety relation** (notes/concurrent/safety.md 3.2): a judgement derivable
with the rules `R` has its meaning in the moded safety relation `𝒮`.  A typing is valid in the
relation of its mode, and has the predicates of its effect.  An equation with the flag `b` holds
of `E b`, if what is valid in `𝒮` is valid in SC.  The hypotheses on the model and on the equality
are those of `CDerOn.sound`; and
- where `R b` has the rule `ro-inv`: the relation of each mode has its safety clause
  (`SafeRel.RoInv`);
- where `R false` has a rule `eq-effect`: what is valid in `𝒮` is valid in SC.
The safety clause of a typing uses the laws and the clauses of the relation and nothing else,
but for `ro-inv`. -/
theorem CDerOn.soundIn (𝒮 : Safety.Moded T Sg) (E : Bool → EqSem T) {Es : EffSem I}
    {R : Bool → CRuleD16 → Prop}
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (hG : EffGens Es Sg 𝓔)
    (hLaw : ∀ b, R b .law → (E b).Sat Es 𝓔 Ax b)
    (hK : R false .eqEffectReg ∨ R false .eqEffectLab → (E false).KeepsEff Es)
    (hDet : ∀ b, R b .det → (E b).DetSound Es) (hU : ∀ b, R b .fixUnif → (E b).Unif)
    (hUN : ∀ b, R b .fixUnifN → (E b).UnifN)
    (hRo : ∀ b, R b .roInv → ∀ μ, (𝒮.rel μ).RoInv Es)
    (hSC : R false .eqEffectReg ∨ R false .eqEffectLab → 𝒮.ToSC 𝓔)
    {j : CJudg T 𝓔} (h : CDerOn Sg 𝓔 Ax R j) : j.SemIn 𝒮 E Es :=
  CDerOn.proof_soundIn 𝒮 E hE hI hW1 hL hSg hG hLaw hK hDet hU hUN hRo hSC h

/-- **(T1), (T2)**: a judgement derivable with the rules `R` has its meaning.  A typing is valid, in
its mode.  An equation with the flag `b` holds of `E b`.  Where `R b` has the rule `law`, `E b`
satisfies the laws at `b`.  Where `R false` has a rule `eq-effect`, `E false` keeps the predicates
of effects.  Where `R b` has the rule `det`, or `fix-unif`, or `fix-unif` for names, `E b` has
what the rule asks. -/
theorem CDerOn.sound (E : Bool → EqSem T) {Es : EffSem I} {R : Bool → CRuleD16 → Prop}
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (hG : EffGens Es Sg 𝓔)
    (hLaw : ∀ b, R b .law → (E b).Sat Es 𝓔 Ax b)
    (hK : R false .eqEffectReg ∨ R false .eqEffectLab → (E false).KeepsEff Es)
    (hDet : ∀ b, R b .det → (E b).DetSound Es) (hU : ∀ b, R b .fixUnif → (E b).Unif)
    (hUN : ∀ b, R b .fixUnifN → (E b).UnifN)
    {j : CJudg T 𝓔} (h : CDerOn Sg 𝓔 Ax R j) : j.Sem E Es :=
  CDerOn.proof_sound E hE hI hW1 hL hSg hG hLaw hK hDet hU hUN h

section Corollaries

variable {Es : EffSem I} (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
  (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (hG : EffGens Es Sg 𝓔)

include hE hI hW1 hL hSg hG

/-- **(T1), without `eq-effect`**: a judgement derivable without the rules `eq-effect` is valid,
with
no hypothesis on equality.  A typing is safe in its mode and has the predicates of its effect.
The two sides of an equation are valid. -/
theorem CDerOn.valid {R : Bool → CRuleD16 → Prop} (hR : ¬ R false .eqEffectReg)
    (hR' : ¬ R false .eqEffectLab)
    {j : CJudg T 𝓔} (h : CDerOn Sg 𝓔 Ax R j) : j.Valid Es :=
  CDerOn.proof_valid hE hI hW1 hL hSg hG hR hR' h

/-- **(T1), for a set of rules**: a judgement derivable with the rules `R` is valid, if there is an
equality of thread trees `E₀` that has what the rules of `R false` ask: the laws that are not
laws of threads where `R false` has the rule `law`, the predicates of effects kept where it has a
rule `eq-effect`, and what `det`, `fix-unif` and `fix-unif` for names ask where it has them.  The
equality at the flag `true` is "both sides are safe", which has what every rule asks: nothing is
asked for the rules of `R true`. -/
theorem CDerOn.valid_of (E₀ : EqSem T) {R : Bool → CRuleD16 → Prop}
    (hLaw : R false .law → E₀.Sat Es 𝓔 Ax false)
    (hK : R false .eqEffectReg ∨ R false .eqEffectLab → E₀.KeepsEff Es)
    (hDet : R false .det → E₀.DetSound Es) (hU : R false .fixUnif → E₀.Unif)
    (hUN : R false .fixUnifN → E₀.UnifN) {j : CJudg T 𝓔}
    (h : CDerOn Sg 𝓔 Ax R j) : j.Valid Es :=
  CDerOn.proof_valid_of hE hI hW1 hL hSg hG E₀ hLaw hK hDet hU hUN h

/-- **(T1), (T2)**, for all the rules: a derivable judgement has its meaning, if each `E b`
satisfies
the laws at `b` and has what `det` and `fix-unif` ask, and `E false` keeps the predicates of
effects. -/
theorem CDer.sound (E : Bool → EqSem T) (hLaw : ∀ b, (E b).Sat Es 𝓔 Ax b)
    (hK : (E false).KeepsEff Es) (hDet : ∀ b, (E b).DetSound Es) (hU : ∀ b, (E b).Unif)
    {j : CJudg T 𝓔} (h : CDer Sg 𝓔 Ax j) : j.Sem E Es :=
  CDer.proof_sound hE hI hW1 hL hSg hG E hLaw hK hDet hU h

/-- A derivable judgement has its meaning, for an equality `E₀` that satisfies the laws that are not
laws of threads, keeps the predicates of effects and has what `det` and `fix-unif` ask, and "both
sides are safe" at the flag `true`. -/
theorem CDer.sound_inner (E₀ : EqSem T) (hLaw : E₀.Sat Es 𝓔 Ax false) (hK : E₀.KeepsEff Es)
    (hDet : E₀.DetSound Es) (hU : E₀.Unif) {j : CJudg T 𝓔} (h : CDer Sg 𝓔 Ax j) :
    j.Sem (E₀.pick (EqSem.ofSafe T hE hW1)) Es :=
  CDer.proof_sound_inner hE hI hW1 hL hSg hG E₀ hLaw hK hDet hU h

/-- **(T1), with `eq-effect`**: a derivable judgement is valid, if there is an equality of thread
trees that satisfies the laws that are not laws of threads, keeps the predicates of effects and
has what `det` and `fix-unif` ask. -/
theorem CDer.valid (E₀ : EqSem T) (hLaw : E₀.Sat Es 𝓔 Ax false) (hK : E₀.KeepsEff Es)
    (hDet : E₀.DetSound Es) (hU : E₀.Unif) {j : CJudg T 𝓔} (h : CDer Sg 𝓔 Ax j) : j.Valid Es :=
  (CDer.sound_inner hE hI hW1 hL hSg hG E₀ hLaw hK hDet hU h).valid

end Corollaries

end Ref

end SSA.Designated
