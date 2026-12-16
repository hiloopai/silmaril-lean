module

public import Silmaril.SSA.KrishnaswamiValidity.Conc.EqSound.Defs
import Silmaril.Proofs.SSA.KrishnaswamiValidity.Conc.EqSound

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqSound.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I}

variable {Sg : SpecsD16 I} {𝓔 : Graded.CEffAlg T} {Ax : CAx9BA T} {Es : EffSemD16 I} {b : Bool}
  (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a)
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (hG : Graded.EffGens Es Sg 𝓔)

include hE hI hW1 hL hSg hG

/-- **(T2), for a set of rules**: an equation with the flag `b` that is derived with the rules of
`R` holds of every `E` that satisfies the laws at `b` and, if `R false` has a rule `eq-effect`,
keeps the predicates of effects; and has what `det`, `fix-unif` and `fix-unif` for names ask,
where `R` has them at the flag `false` or at `b`: `E` is the equality at both flags. -/
theorem Graded.CDerOn.eq_sound_of (E : EqSemD16 T) (hLaw : E.SatGraded Es 𝓔 Ax b) {R : Bool → CRuleD16 → Prop}
    (hK : R false .eqEffectReg ∨ R false .eqEffectLab → E.KeepsEff Es)
    (hDet : R false .det ∨ R b .det → E.DetSound9BA Es)
    (hU : R false .fixUnif ∨ R b .fixUnif → E.Unif)
    (hUN : R false .fixUnifN ∨ R b .fixUnifN → E.UnifN) {j : CEqJ9BA T}
    (h : Graded.CDerOn Sg 𝓔 Ax R (j.judgGraded b)) : j.Holds E :=
  Graded.CDerOn.proof_eq_sound_of hE hI hW1 hL hSg hG E hLaw hK hDet hU hUN h

/-- **(T2), without `eq-effect`**: an equation with the flag `b` that is derived without the rules
`eq-effect` holds of every `E` that satisfies the laws at `b`. -/
theorem Graded.CDerOn.eq_sound (E : EqSemD16 T) (hLaw : E.SatGraded Es 𝓔 Ax b) {R : Bool → CRuleD16 → Prop}
    (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab)
    (hDet : R false .det ∨ R b .det → E.DetSound9BA Es)
    (hU : R false .fixUnif ∨ R b .fixUnif → E.Unif)
    (hUN : R false .fixUnifN ∨ R b .fixUnifN → E.UnifN) {j : CEqJ9BA T}
    (h : Graded.CDerOn Sg 𝓔 Ax R (j.judgGraded b)) : j.Holds E :=
  Graded.CDerOn.eq_sound_of hE hI hW1 hL hSg hG E hLaw (fun h => (h.elim hR hR').elim) hDet hU hUN h

variable {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {L : LTyRD16 T.parts Γ l}

/-- The two sides of an equation of regions derived without `eq-effect` are valid. -/
theorem Graded.CDerOn.eq_valid {R : Bool → CRuleD16 → Prop} (hR : ¬ R false .eqEffectReg)
    (hR' : ¬ R false .eqEffectLab)
    {r r' : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ} (h : Graded.CDerOn Sg 𝓔 Ax R (.eqReg b L r r' P)) :
    CValidReg9BA L r P ∧ CValidReg9BA L r' P :=
  (Graded.CDerOn.valid hE hI hW1 hL hSg hG hR hR' h).1

/-- The two sides of an equation of label terms derived without `eq-effect` are valid. -/
theorem Graded.CDerOn.eq_valid_lab {R : Bool → CRuleD16 → Prop} (hR : ¬ R false .eqEffectReg)
    (hR' : ¬ R false .eqEffectLab) {t t' : CTm9BA T Γ ξ l (.lab k)} {M : LTyRD16 T.parts Γ k}
    (h : Graded.CDerOn Sg 𝓔 Ax R (.eqLab b L t t' M)) : CValidLab9BA L t M ∧ CValidLab9BA L t' M :=
  (Graded.CDerOn.valid hE hI hW1 hL hSg hG hR hR' h).1

/-- The two sides of a derived equation of regions are valid, if there is an equality of thread
trees that satisfies the laws that are not laws of threads and keeps the predicates of effects. -/
theorem Graded.CEq.valid (E₀ : EqSemD16 T) (hLaw : E₀.SatGraded Es 𝓔 Ax false) (hK : E₀.KeepsEff Es)
    (hDet : E₀.DetSound9BA Es) (hU : E₀.Unif) {r r' : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ}
    (h : Graded.CEq Sg 𝓔 Ax b (.reg L r r' P)) : CValidReg9BA L r P ∧ CValidReg9BA L r' P :=
  (Graded.CDer.valid hE hI hW1 hL hSg hG E₀ hLaw hK hDet hU h).1

/-- The two sides of a derived equation of label terms are valid, under the same hypothesis. -/
theorem Graded.CEq.valid_lab (E₀ : EqSemD16 T) (hLaw : E₀.SatGraded Es 𝓔 Ax false) (hK : E₀.KeepsEff Es)
    (hDet : E₀.DetSound9BA Es) (hU : E₀.Unif) {t t' : CTm9BA T Γ ξ l (.lab k)} {M : LTyRD16 T.parts Γ k}
    (h : Graded.CEq Sg 𝓔 Ax b (.lab L t t' M)) : CValidLab9BA L t M ∧ CValidLab9BA L t' M :=
  (Graded.CDer.valid hE hI hW1 hL hSg hG E₀ hLaw hK hDet hU h).1

end Ref

end SSA
