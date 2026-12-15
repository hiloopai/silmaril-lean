module

public import Silmaril.SSA.Krishnaswami.Conc.EqSound.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Conc.EqSound

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqSound.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I}

variable {Sg : Specs I} {𝓔 : CEffAlg T} {Ax : CAx T} {Es : EffSem I} {b : Bool}
  (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hW2 : NomSepAlg.W2 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (hG : EffGens Es Sg 𝓔)

include hE hI hW1 hW2 hL hSg hG

/-- **(T2), for a set of rules**: an equation with the flag `b` that is derived with the rules of
`R` holds of every `E` that satisfies the laws at `b` and, if `R` has a rule `eq-effect`, keeps the
predicates of effects. -/
theorem CDerOn.eq_sound_of (E : EqSem T) (hLaw : E.Sat Es 𝓔 Ax b) {R : CRule → Prop}
    (hK : R .eqEffectReg ∨ R .eqEffectLab → E.KeepsEff Es) {j : CEqJ T}
    (h : CDerOn Sg 𝓔 Ax R (j.judg b)) : j.Holds E :=
  CDerOn.proof_eq_sound_of hE hI hW1 hW2 hL hSg hG E hLaw hK h

/-- **(T2), without `eq-effect`**: an equation with the flag `b` that is derived without the rules
`eq-effect` holds of every `E` that satisfies the laws at `b`. -/
theorem CDerOn.eq_sound (E : EqSem T) (hLaw : E.Sat Es 𝓔 Ax b) {R : CRule → Prop}
    (hR : ¬ R .eqEffectReg) (hR' : ¬ R .eqEffectLab) {j : CEqJ T}
    (h : CDerOn Sg 𝓔 Ax R (j.judg b)) : j.Holds E :=
  CDerOn.eq_sound_of hE hI hW1 hW2 hL hSg hG E hLaw (fun h => (h.elim hR hR').elim) h

variable {Γ : Ctx S} {l k : S.LTy} {L : LTyR T.parts Γ l}

/-- The two sides of an equation of regions derived without `eq-effect` are valid. -/
theorem CDerOn.eq_valid {R : CRule → Prop} (hR : ¬ R .eqEffectReg) (hR' : ¬ R .eqEffectLab)
    {r r' : CTm T Γ l .reg} {P : CAssn T Γ} (h : CDerOn Sg 𝓔 Ax R (.eqReg b L r r' P)) :
    CValidReg L r P ∧ CValidReg L r' P :=
  (CDerOn.valid hE hI hW1 hW2 hL hSg hG hR hR' h).1

/-- The two sides of an equation of label terms derived without `eq-effect` are valid. -/
theorem CDerOn.eq_valid_lab {R : CRule → Prop} (hR : ¬ R .eqEffectReg)
    (hR' : ¬ R .eqEffectLab) {t t' : CTm T Γ l (.lab k)} {M : LTyR T.parts Γ k}
    (h : CDerOn Sg 𝓔 Ax R (.eqLab b L t t' M)) : CValidLab L t M ∧ CValidLab L t' M :=
  (CDerOn.valid hE hI hW1 hW2 hL hSg hG hR hR' h).1

/-- The two sides of a derived equation of regions are valid, if there is an equality of thread
trees that satisfies the laws that are not laws of threads and keeps the predicates of effects. -/
theorem CEq.valid (E₀ : EqSem T) (hLaw : E₀.Sat Es 𝓔 Ax false) (hK : E₀.KeepsEff Es)
    {r r' : CTm T Γ l .reg} {P : CAssn T Γ} (h : CEq Sg 𝓔 Ax b (.reg L r r' P)) :
    CValidReg L r P ∧ CValidReg L r' P :=
  (CDer.valid hE hI hW1 hW2 hL hSg hG E₀ hLaw hK h).1

/-- The two sides of a derived equation of label terms are valid, under the same hypothesis. -/
theorem CEq.valid_lab (E₀ : EqSem T) (hLaw : E₀.Sat Es 𝓔 Ax false) (hK : E₀.KeepsEff Es)
    {t t' : CTm T Γ l (.lab k)} {M : LTyR T.parts Γ k} (h : CEq Sg 𝓔 Ax b (.lab L t t' M)) :
    CValidLab L t M ∧ CValidLab L t' M :=
  (CDer.valid hE hI hW1 hW2 hL hSg hG E₀ hLaw hK h).1

end Ref

end SSA
