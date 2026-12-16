module

public import Silmaril.SSA.Krishnaswami9BA.Conc.Sound.Defs
import Silmaril.Proofs.SSA.Krishnaswami9BA.Conc.Sound

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/Sound.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {𝓔 : CEffAlg9BA T}

/-- A judgement that has its meaning is valid: the two sides of an equation are valid. -/
theorem CJudg9BA.Sem.valid {E : Bool → EqSemD16 T} {Es : EffSemD16 I} {j : CJudg9BA T 𝓔} (h : j.Sem E Es) :
    j.Valid Es :=
  CJudg9BA.Sem.proof_valid h

variable {Sg : SpecsD16 I} {Ax : CAx9BA T}

/-- A judgement that has its meaning in a relation over SC is valid. -/
theorem CJudg9BA.SemIn.valid {𝒮 : Safety.Moded T Sg} {E : Bool → EqSemD16 T} {Es : EffSemD16 I}
    {j : CJudg9BA T 𝓔} (h : j.SemIn 𝒮 E Es) (hS : 𝒮.ToSC 𝓔) : j.Valid Es :=
  CJudg9BA.SemIn.proof_valid h hS

/-- In the relation of SC the meaning of a judgement is `CJudg.Sem`. -/
theorem CJudg9BA.semIn_sc (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) {E : Bool → EqSemD16 T} {Es : EffSemD16 I}
    {j : CJudg9BA T 𝓔} : j.SemIn (scSafety hE hI hW1 hL hSg) E Es ↔ j.Sem E Es :=
  CJudg9BA.proof_semIn_sc hE hI hW1 hL hSg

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
theorem CDerOn9BA.soundIn (𝒮 : Safety.Moded T Sg) (E : Bool → EqSemD16 T) {Es : EffSemD16 I}
    {R : Bool → CRuleD16 → Prop}
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (hG : EffGens9BA Es Sg 𝓔)
    (hLaw : ∀ b, R b .law → (E b).Sat9BA Es 𝓔 Ax b)
    (hK : R false .eqEffectReg ∨ R false .eqEffectLab → (E false).KeepsEff Es)
    (hDet : ∀ b, R b .det → (E b).DetSound9BA Es) (hU : ∀ b, R b .fixUnif → (E b).Unif)
    (hUN : ∀ b, R b .fixUnifN → (E b).UnifN)
    (hRo : ∀ b, R b .roInv → ∀ μ, (𝒮.rel μ).RoInv Es)
    (hSC : R false .eqEffectReg ∨ R false .eqEffectLab → 𝒮.ToSC 𝓔)
    {j : CJudg9BA T 𝓔} (h : CDerOn9BA Sg 𝓔 Ax R j) : j.SemIn 𝒮 E Es :=
  CDerOn9BA.proof_soundIn 𝒮 E hE hI hW1 hL hSg hG hLaw hK hDet hU hUN hRo hSC h

/-- **(T1), (T2)**: a judgement derivable with the rules `R` has its meaning.  A typing is valid, in
its mode.  An equation with the flag `b` holds of `E b`.  Where `R b` has the rule `law`, `E b`
satisfies the laws at `b`.  Where `R false` has a rule `eq-effect`, `E false` keeps the predicates
of effects.  Where `R b` has the rule `det`, or `fix-unif`, or `fix-unif` for names, `E b` has
what the rule asks. -/
theorem CDerOn9BA.sound (E : Bool → EqSemD16 T) {Es : EffSemD16 I} {R : Bool → CRuleD16 → Prop}
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (hG : EffGens9BA Es Sg 𝓔)
    (hLaw : ∀ b, R b .law → (E b).Sat9BA Es 𝓔 Ax b)
    (hK : R false .eqEffectReg ∨ R false .eqEffectLab → (E false).KeepsEff Es)
    (hDet : ∀ b, R b .det → (E b).DetSound9BA Es) (hU : ∀ b, R b .fixUnif → (E b).Unif)
    (hUN : ∀ b, R b .fixUnifN → (E b).UnifN)
    {j : CJudg9BA T 𝓔} (h : CDerOn9BA Sg 𝓔 Ax R j) : j.Sem E Es :=
  CDerOn9BA.proof_sound E hE hI hW1 hL hSg hG hLaw hK hDet hU hUN h

section Corollaries

variable {Es : EffSemD16 I} (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
  (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (hG : EffGens9BA Es Sg 𝓔)

include hE hI hW1 hL hSg hG

/-- **(T1), without `eq-effect`**: a judgement derivable without the rules `eq-effect` is valid, with
no hypothesis on equality.  A typing is safe in its mode and has the predicates of its effect.
The two sides of an equation are valid. -/
theorem CDerOn9BA.valid {R : Bool → CRuleD16 → Prop} (hR : ¬ R false .eqEffectReg)
    (hR' : ¬ R false .eqEffectLab)
    {j : CJudg9BA T 𝓔} (h : CDerOn9BA Sg 𝓔 Ax R j) : j.Valid Es :=
  CDerOn9BA.proof_valid hE hI hW1 hL hSg hG hR hR' h

/-- **(T1), for a set of rules**: a judgement derivable with the rules `R` is valid, if there is an
equality of thread trees `E₀` that has what the rules of `R false` ask: the laws that are not
laws of threads where `R false` has the rule `law`, the predicates of effects kept where it has a
rule `eq-effect`, and what `det`, `fix-unif` and `fix-unif` for names ask where it has them.  The
equality at the flag `true` is "both sides are safe", which has what every rule asks: nothing is
asked for the rules of `R true`. -/
theorem CDerOn9BA.valid_of (E₀ : EqSemD16 T) {R : Bool → CRuleD16 → Prop}
    (hLaw : R false .law → E₀.Sat9BA Es 𝓔 Ax false)
    (hK : R false .eqEffectReg ∨ R false .eqEffectLab → E₀.KeepsEff Es)
    (hDet : R false .det → E₀.DetSound9BA Es) (hU : R false .fixUnif → E₀.Unif)
    (hUN : R false .fixUnifN → E₀.UnifN) {j : CJudg9BA T 𝓔}
    (h : CDerOn9BA Sg 𝓔 Ax R j) : j.Valid Es :=
  CDerOn9BA.proof_valid_of hE hI hW1 hL hSg hG E₀ hLaw hK hDet hU hUN h

/-- **(T1), (T2)**, for all the rules: a derivable judgement has its meaning, if each `E b` satisfies
the laws at `b` and has what `det` and `fix-unif` ask, and `E false` keeps the predicates of
effects. -/
theorem CDer9BA.sound (E : Bool → EqSemD16 T) (hLaw : ∀ b, (E b).Sat9BA Es 𝓔 Ax b)
    (hK : (E false).KeepsEff Es) (hDet : ∀ b, (E b).DetSound9BA Es) (hU : ∀ b, (E b).Unif)
    {j : CJudg9BA T 𝓔} (h : CDer9BA Sg 𝓔 Ax j) : j.Sem E Es :=
  CDer9BA.proof_sound hE hI hW1 hL hSg hG E hLaw hK hDet hU h

/-- A derivable judgement has its meaning, for an equality `E₀` that satisfies the laws that are not
laws of threads, keeps the predicates of effects and has what `det` and `fix-unif` ask, and "both
sides are safe" at the flag `true`. -/
theorem CDer9BA.sound_inner (E₀ : EqSemD16 T) (hLaw : E₀.Sat9BA Es 𝓔 Ax false) (hK : E₀.KeepsEff Es)
    (hDet : E₀.DetSound9BA Es) (hU : E₀.Unif) {j : CJudg9BA T 𝓔} (h : CDer9BA Sg 𝓔 Ax j) :
    j.Sem (E₀.pick (EqSemD16.ofSafe T hE hW1)) Es :=
  CDer9BA.proof_sound_inner hE hI hW1 hL hSg hG E₀ hLaw hK hDet hU h

/-- **(T1), with `eq-effect`**: a derivable judgement is valid, if there is an equality of thread
trees that satisfies the laws that are not laws of threads, keeps the predicates of effects and
has what `det` and `fix-unif` ask. -/
theorem CDer9BA.valid (E₀ : EqSemD16 T) (hLaw : E₀.Sat9BA Es 𝓔 Ax false) (hK : E₀.KeepsEff Es)
    (hDet : E₀.DetSound9BA Es) (hU : E₀.Unif) {j : CJudg9BA T 𝓔} (h : CDer9BA Sg 𝓔 Ax j) : j.Valid Es :=
  (CDer9BA.sound_inner hE hI hW1 hL hSg hG E₀ hLaw hK hDet hU h).valid

end Corollaries

end Ref

end SSA
