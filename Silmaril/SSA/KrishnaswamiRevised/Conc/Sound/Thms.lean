module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.Sound.Defs
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Conc.Sound

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/Sound.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {𝓔 : CEffAlgRev T}

/-- A judgement that has its meaning is valid: the two sides of an equation are valid. -/
theorem CJudgRev.Sem.valid {E : Bool → EqSemRev T} {Es : EffSem I} {j : CJudgRev T 𝓔} (h : j.Sem E Es) :
    j.Valid Es :=
  CJudgRev.Sem.proof_valid h

/-- `sub-effect`, for the effect clause.  At an assertion that entails `⊥` the clause asks nothing;
elsewhere the predicates are closed downwards, (F5). -/
theorem CEffRegRev.subEffect {Es : EffSem I} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l}
    {r : CTm T Γ l .reg} {P : CAssn T Γ} {ε ε' : 𝓔.E Γ} (h : CEffRegRev Es L r P (𝓔.fx ε))
    (hle : 𝓔.le P ε ε') : CEffRegRev Es L r P (𝓔.fx ε') :=
  CEffRegRev.proof_subEffect h hle

variable {Sg : Specs I} {Ax : CAx T}

/-- **(T1), (T2)**: a judgement derivable with the rules `R` has its meaning.  A typing is valid, in
its mode.  An equation with the flag `b` holds of `E b`.  Where `R` has the rule `law`, each `E b`
satisfies the laws at `b`.  Where `R` has a rule `eq-effect`, `E false` keeps the predicates of
effects.  Where `R` has the rule `det`, or `fix-unif`, each `E b` has what the rule asks. -/
theorem CDerOnRev.sound (E : Bool → EqSemRev T) {Es : EffSem I} {R : CRuleRev → Prop}
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hW2 : NomSepAlg.W2 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (hG : EffGensRev Es Sg 𝓔)
    (hLaw : R .law → ∀ b, (E b).Sat Es 𝓔 Ax b)
    (hK : R .eqEffectReg ∨ R .eqEffectLab → (E false).KeepsEff Es)
    (hDet : R .det → ∀ b, (E b).DetSound Es) (hU : R .fixUnif → ∀ b, (E b).Unif)
    {j : CJudgRev T 𝓔} (h : CDerOnRev Sg 𝓔 Ax R j) : j.Sem E Es :=
  CDerOnRev.proof_sound E hE hI hW1 hW2 hL hSg hG hLaw hK hDet hU h

section Corollaries

variable {Es : EffSem I} (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
  (hW1 : NomSepAlg.W1 𝔸 W) (hW2 : NomSepAlg.W2 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (hG : EffGensRev Es Sg 𝓔)

include hE hI hW1 hW2 hL hSg hG

/-- **(T1), without `eq-effect`**: a judgement derivable without the rules `eq-effect` is valid, with
no hypothesis on equality.  A typing is safe in its mode and has the predicates of its effect.
The two sides of an equation are valid. -/
theorem CDerOnRev.valid {R : CRuleRev → Prop} (hR : ¬ R .eqEffectReg) (hR' : ¬ R .eqEffectLab)
    {j : CJudgRev T 𝓔} (h : CDerOnRev Sg 𝓔 Ax R j) : j.Valid Es :=
  (CDerOnRev.sound (fun _ => EqSemRev.ofSafe T hE hW1) hE hI hW1 hW2 hL hSg hG
    (fun _ b => EqSemRev.ofSafe_sat hE hW1 Es b) (fun h => (h.elim hR hR').elim)
    (fun _ _ => EqSemRev.ofSafe_detSound hE hW1 Es) (fun _ _ => EqSemRev.ofSafe_unif hE hW1) h).valid

/-- **(T1), for a set of rules**: a judgement derivable with the rules `R` is valid, if there is an
equality of thread trees `E₀` that has what the rules of `R` ask: the laws that are not laws of
threads where `R` has the rule `law`, the predicates of effects kept where `R` has a rule
`eq-effect`, and what `det` and `fix-unif` ask where `R` has them.  The equality at the flag `true`
is "both sides are safe". -/
theorem CDerOnRev.valid_of (E₀ : EqSemRev T) {R : CRuleRev → Prop}
    (hLaw : R .law → E₀.Sat Es 𝓔 Ax false)
    (hK : R .eqEffectReg ∨ R .eqEffectLab → E₀.KeepsEff Es) (hDet : R .det → E₀.DetSound Es)
    (hU : R .fixUnif → E₀.Unif) {j : CJudgRev T 𝓔} (h : CDerOnRev Sg 𝓔 Ax R j) : j.Valid Es :=
  CDerOnRev.proof_valid_of hE hI hW1 hW2 hL hSg hG E₀ hLaw hK hDet hU h

/-- **(T1), (T2)**, for all the rules: a derivable judgement has its meaning, if each `E b` satisfies
the laws at `b` and has what `det` and `fix-unif` ask, and `E false` keeps the predicates of
effects. -/
theorem CDerRev.sound (E : Bool → EqSemRev T) (hLaw : ∀ b, (E b).Sat Es 𝓔 Ax b)
    (hK : (E false).KeepsEff Es) (hDet : ∀ b, (E b).DetSound Es) (hU : ∀ b, (E b).Unif)
    {j : CJudgRev T 𝓔} (h : CDerRev Sg 𝓔 Ax j) : j.Sem E Es :=
  CDerRev.proof_sound hE hI hW1 hW2 hL hSg hG E hLaw hK hDet hU h

/-- A derivable judgement has its meaning, for an equality `E₀` that satisfies the laws that are not
laws of threads, keeps the predicates of effects and has what `det` and `fix-unif` ask, and "both
sides are safe" at the flag `true`. -/
theorem CDerRev.sound_inner (E₀ : EqSemRev T) (hLaw : E₀.Sat Es 𝓔 Ax false) (hK : E₀.KeepsEff Es)
    (hDet : E₀.DetSound Es) (hU : E₀.Unif) {j : CJudgRev T 𝓔} (h : CDerRev Sg 𝓔 Ax j) :
    j.Sem (E₀.pick (EqSemRev.ofSafe T hE hW1)) Es :=
  CDerRev.proof_sound_inner hE hI hW1 hW2 hL hSg hG E₀ hLaw hK hDet hU h

/-- **(T1), with `eq-effect`**: a derivable judgement is valid, if there is an equality of thread
trees that satisfies the laws that are not laws of threads, keeps the predicates of effects and
has what `det` and `fix-unif` ask. -/
theorem CDerRev.valid (E₀ : EqSemRev T) (hLaw : E₀.Sat Es 𝓔 Ax false) (hK : E₀.KeepsEff Es)
    (hDet : E₀.DetSound Es) (hU : E₀.Unif) {j : CJudgRev T 𝓔} (h : CDerRev Sg 𝓔 Ax j) : j.Valid Es :=
  (CDerRev.sound_inner hE hI hW1 hW2 hL hSg hG E₀ hLaw hK hDet hU h).valid

end Corollaries

end Ref

end SSA
