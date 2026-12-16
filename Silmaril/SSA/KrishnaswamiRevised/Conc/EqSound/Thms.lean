module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.EqSound.Defs
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Conc.EqSound

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqSound.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I}

variable {Sg : Specs I} {𝓔 : CEffAlgRev T} {Ax : CAx T} {Es : EffSem I} {b : Bool}
  (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hW2 : NomSepAlg.W2 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (hG : EffGensRev Es Sg 𝓔)

include hE hI hW1 hW2 hL hSg hG

/-- **(T2), for a set of rules**: an equation with the flag `b` that is derived with the rules of
`R` holds of every `E` that satisfies the laws at `b` and, if `R` has a rule `eq-effect`, keeps the
predicates of effects. -/
theorem CDerOnRev.eq_sound_of (E : EqSemRev T) (hLaw : E.Sat Es 𝓔 Ax b) {R : CRuleRev → Prop}
    (hK : R .eqEffectReg ∨ R .eqEffectLab → E.KeepsEff Es)
    (hDet : R .det → E.DetSound Es) (hU : R .fixUnif → E.Unif) {j : CEqJ T}
    (h : CDerOnRev Sg 𝓔 Ax R (j.judgRev b)) : j.HoldsRev E :=
  CDerOnRev.proof_eq_sound_of hE hI hW1 hW2 hL hSg hG E hLaw hK hDet hU h

/-- **(T2), without `eq-effect`**: an equation with the flag `b` that is derived without the rules
`eq-effect` holds of every `E` that satisfies the laws at `b`. -/
theorem CDerOnRev.eq_sound (E : EqSemRev T) (hLaw : E.Sat Es 𝓔 Ax b) {R : CRuleRev → Prop}
    (hR : ¬ R .eqEffectReg) (hR' : ¬ R .eqEffectLab) (hDet : R .det → E.DetSound Es)
    (hU : R .fixUnif → E.Unif) {j : CEqJ T}
    (h : CDerOnRev Sg 𝓔 Ax R (j.judgRev b)) : j.HoldsRev E :=
  CDerOnRev.eq_sound_of hE hI hW1 hW2 hL hSg hG E hLaw (fun h => (h.elim hR hR').elim) hDet hU h

variable {Γ : Ctx S} {l k : S.LTy} {L : LTyR T.parts Γ l}

/-- The two sides of an equation of regions derived without `eq-effect` are valid. -/
theorem CDerOnRev.eq_valid {R : CRuleRev → Prop} (hR : ¬ R .eqEffectReg) (hR' : ¬ R .eqEffectLab)
    {r r' : CTm T Γ l .reg} {P : CAssn T Γ} (h : CDerOnRev Sg 𝓔 Ax R (.eqReg b L r r' P)) :
    CValidRegRev L r P ∧ CValidRegRev L r' P :=
  (CDerOnRev.valid hE hI hW1 hW2 hL hSg hG hR hR' h).1

/-- The two sides of an equation of label terms derived without `eq-effect` are valid. -/
theorem CDerOnRev.eq_valid_lab {R : CRuleRev → Prop} (hR : ¬ R .eqEffectReg)
    (hR' : ¬ R .eqEffectLab) {t t' : CTm T Γ l (.lab k)} {M : LTyR T.parts Γ k}
    (h : CDerOnRev Sg 𝓔 Ax R (.eqLab b L t t' M)) : CValidLabRev L t M ∧ CValidLabRev L t' M :=
  (CDerOnRev.valid hE hI hW1 hW2 hL hSg hG hR hR' h).1

/-- The two sides of a derived equation of regions are valid, if there is an equality of thread
trees that satisfies the laws that are not laws of threads and keeps the predicates of effects. -/
theorem CEqRev.valid (E₀ : EqSemRev T) (hLaw : E₀.Sat Es 𝓔 Ax false) (hK : E₀.KeepsEff Es)
    (hDet : E₀.DetSound Es) (hU : E₀.Unif) {r r' : CTm T Γ l .reg} {P : CAssn T Γ}
    (h : CEqRev Sg 𝓔 Ax b (.reg L r r' P)) : CValidRegRev L r P ∧ CValidRegRev L r' P :=
  (CDerRev.valid hE hI hW1 hW2 hL hSg hG E₀ hLaw hK hDet hU h).1

/-- The two sides of a derived equation of label terms are valid, under the same hypothesis. -/
theorem CEqRev.valid_lab (E₀ : EqSemRev T) (hLaw : E₀.Sat Es 𝓔 Ax false) (hK : E₀.KeepsEff Es)
    (hDet : E₀.DetSound Es) (hU : E₀.Unif) {t t' : CTm T Γ l (.lab k)} {M : LTyR T.parts Γ k}
    (h : CEqRev Sg 𝓔 Ax b (.lab L t t' M)) : CValidLabRev L t M ∧ CValidLabRev L t' M :=
  (CDerRev.valid hE hI hW1 hW2 hL hSg hG E₀ hLaw hK hDet hU h).1

end Ref

end SSA
