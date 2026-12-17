module

public import Silmaril.SSA.KrishnaswamiRunOrder.Conc.MetaGen.Defs
import Silmaril.Proofs.SSA.KrishnaswamiRunOrder.Conc.MetaGen

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaGen.lean
   Revision aec6fb553e800aebde68380dab7b86ef6da49fba. See docs/ssa/ssa-v2/krishnaswami-run-order.md. -/

@[expose] public section

namespace SSA.RunOrder

open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Specified.Ref (OpSpecs)

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {Γ : Ctx S} {ξ : Comp Γ}

variable {T : ThrModel I 𝒩} {𝓔 : CEffAlg T} {Sg : OpSpecs T} {Ax : CAx T}

section Closure

variable {R : Bool → CRuleD16 → Prop} {X : CJudg T 𝓔 → Prop} {l k : S.LTy}

namespace GenReg

/-- `conseq` and `sub-effect` after the block.  The inequation is at the stronger assertion; it
goes to the leaves. -/
theorem subEffect {μ : Mode} {L : LTyR T.parts Γ l} {r : CTm T Γ ξ l .reg} {P : CAssn T Γ}
    {ε : 𝓔.E Γ} (h : GenReg Sg Ax R X μ L r P ε) :
    ∀ {P' : CAssn T Γ} {ε' : 𝓔.E Γ}, P'.Entails P → 𝓔.le P' ε ε' → GenReg Sg Ax R X μ L r P' ε' :=
  @proof_subEffect 𝔸 _ _ S 𝒟 𝒩 W _ I Γ ξ T 𝓔 Sg Ax R X l μ L r P ε h

/-- `conseq` after the block. -/
theorem conseq {μ : Mode} {L : LTyR T.parts Γ l} {r : CTm T Γ ξ l .reg} {P P' : CAssn T Γ}
    {ε : 𝓔.E Γ} (h : GenReg Sg Ax R X μ L r P ε) (hP : P'.Entails P) : GenReg Sg Ax R X μ L r P' ε :=
  proof_conseq h hP

/-- The narrowing of the stoup after the block. -/
theorem narrow {μ : Mode} {L : LTyR T.parts Γ l} {r : CTm T Γ ξ l .reg} {P : CAssn T Γ}
    {ε : 𝓔.E Γ} (h : GenReg Sg Ax R X μ L r P ε) :
    ∀ {L' : LTyR T.parts Γ l}, SubD L' L → GenReg Sg Ax R X μ L' r P ε :=
  @proof_narrow 𝔸 _ _ S 𝒟 𝒩 W _ I Γ ξ T 𝓔 Sg Ax R X l μ L r P ε h

/-- forget-↓ after the block. -/
theorem toMode {μ : Mode} {L : LTyR T.parts Γ l} {r : CTm T Γ ξ l .reg} {P : CAssn T Γ}
    {ε : 𝓔.E Γ} (h : GenReg Sg Ax R X μ L r P ε) :
    ∀ {μ' : Mode}, Mode.Below μ' μ → GenReg Sg Ax R X μ' L r P ε :=
  @proof_toMode 𝔸 _ _ S 𝒟 𝒩 W _ I Γ ξ T 𝓔 Sg Ax R X l μ L r P ε h

/-- More rules and more premises. -/
theorem mono {R' : Bool → CRuleD16 → Prop} {Y : CJudg T 𝓔 → Prop} (hR : ∀ b c, R b c → R' b c)
    (hX : ∀ j, X j → Y j) {μ : Mode} {L : LTyR T.parts Γ l} {r : CTm T Γ ξ l .reg} {P : CAssn T Γ}
    {ε : 𝓔.E Γ} (h : GenReg Sg Ax R X μ L r P ε) : GenReg Sg Ax R' Y μ L r P ε :=
  proof_mono hR hX h

/-- The converse of generation: the block is derivable. -/
theorem toOn (hS : ∀ c, c.isGen = true → R false c) {μ : Mode} {L : LTyR T.parts Γ l}
    {r : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : GenReg Sg Ax R (CDerOn Sg 𝓔 Ax R) μ L r P ε) : CDerOn Sg 𝓔 Ax R (.reg μ L r P ε) :=
  proof_toOn hS h

end GenReg

namespace GenLab

/-- `sub` after the block. -/
theorem sub {μ : Mode} {L : LTyR T.parts Γ l} {t : CTm T Γ ξ l (.lab k)} {M M' : LTyR T.parts Γ k}
    (h : GenLab Sg Ax R X μ L t M) (hM : SubD M M') : GenLab Sg Ax R X μ L t M' :=
  proof_sub h hM

/-- The narrowing of the stoup after the block. -/
theorem narrow {μ : Mode} {L : LTyR T.parts Γ l} {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}
    (h : GenLab Sg Ax R X μ L t M) :
    ∀ {L' : LTyR T.parts Γ l}, SubD L' L → GenLab Sg Ax R X μ L' t M :=
  @proof_narrow 𝔸 _ _ S 𝒟 𝒩 W _ I Γ ξ T 𝓔 Sg Ax R X l k μ L t M h

/-- forget-↓ after the block. -/
theorem toMode {μ : Mode} {L : LTyR T.parts Γ l} {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}
    (h : GenLab Sg Ax R X μ L t M) :
    ∀ {μ' : Mode}, Mode.Below μ' μ → GenLab Sg Ax R X μ' L t M :=
  @proof_toMode 𝔸 _ _ S 𝒟 𝒩 W _ I Γ ξ T 𝓔 Sg Ax R X l k μ L t M h

/-- More rules and more premises. -/
theorem mono {R' : Bool → CRuleD16 → Prop} {Y : CJudg T 𝓔 → Prop} (hR : ∀ b c, R b c → R' b c)
    (hX : ∀ j, X j → Y j) {μ : Mode} {L : LTyR T.parts Γ l} {t : CTm T Γ ξ l (.lab k)}
    {M : LTyR T.parts Γ k} (h : GenLab Sg Ax R X μ L t M) : GenLab Sg Ax R' Y μ L t M :=
  proof_mono hR hX h

/-- The converse of generation: the block is derivable. -/
theorem toOn (hS : ∀ c, c.isGen = true → R false c) {μ : Mode} {L : LTyR T.parts Γ l}
    {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}
    (h : GenLab Sg Ax R (CDerOn Sg 𝓔 Ax R) μ L t M) : CDerOn Sg 𝓔 Ax R (.lab μ L t M) :=
  proof_toOn hS h

end GenLab

theorem CJudg.Gen.mono {R' : Bool → CRuleD16 → Prop} {Y : CJudg T 𝓔 → Prop}
    (hR : ∀ b c, R b c → R' b c)
    (hX : ∀ j, X j → Y j) {j : CJudg T 𝓔} (h : CJudg.Gen Sg Ax R X j) : CJudg.Gen Sg Ax R' Y j :=
  CJudg.Gen.proof_mono hR hX h

theorem CJudg.Gen.toOn (hS : ∀ c, c.isGen = true → R false c) {j : CJudg T 𝓔}
    (h : CJudg.Gen Sg Ax R (CDerOn Sg 𝓔 Ax R) j) : CDerOn Sg 𝓔 Ax R j :=
  CJudg.Gen.proof_toOn hS h

end Closure

variable {R : Bool → CRuleD16 → Prop}

/-- Generation, for a set of rules without `frame`, `then`, `ro-inv` and `eq-effect`: by induction
on the derivation.  The rule of a former is a leaf; a structural rule is added to the block. -/
theorem CDerOn.gen_of_noFrame
    (hR : ∀ c, R false c → c ≠ .frameReg ∧ c ≠ .frameLab ∧ c ≠ .thenReg ∧ c ≠ .thenLab ∧
      c ≠ .roInv ∧ c ≠ .eqEffectReg ∧ c ≠ .eqEffectLab)
    {j : CJudg T 𝓔} (h : CDerOn Sg 𝓔 Ax R j) : CJudg.Gen Sg Ax R (CDerOn Sg 𝓔 Ax R) j :=
  CDerOn.proof_gen_of_noFrame hR h

/-- **(S6) Generation.**  With a set of rules that has the structural rules of the block and
neither `ro-inv` nor `eq-effect`, a derivable typing is the conclusion of the block of structural
rules after instances of the rule of its former, whose premises are derivable.  By (S5) and (S13)
the rules `frame` and `then` are first taken out of the derivation; a typing without `eq-effect`
has no equation in its derivation, so nothing is asked of the laws. -/
theorem CDerOn.gen (hS : ∀ c, c.isGen = true → R false c) (hI : ¬ R false .roInv)
    (hE : ¬ R false .eqEffectReg)
    (hE' : ¬ R false .eqEffectLab) {j : CJudg T 𝓔} (h : CDerOn Sg 𝓔 Ax R j) (hj : j.IsTy) :
    CJudg.Gen Sg Ax R (CDerOn Sg 𝓔 Ax R) j :=
  CDerOn.proof_gen hS hI hE hE' h hj

/-- **(S6)**, for a region. -/
theorem CDerOn.gen_reg (hS : ∀ c, c.isGen = true → R false c) (hI : ¬ R false .roInv)
    (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab) {μ : Mode} {l : S.LTy}
    {L : LTyR T.parts Γ l} {r : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : CDerOn Sg 𝓔 Ax R (.reg μ L r P ε)) : GenReg Sg Ax R (CDerOn Sg 𝓔 Ax R) μ L r P ε :=
  h.gen hS hI hE hE' trivial

/-- **(S6)**, for a label term. -/
theorem CDerOn.gen_lab (hS : ∀ c, c.isGen = true → R false c) (hI : ¬ R false .roInv)
    (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab) {μ : Mode} {l k : S.LTy}
    {L : LTyR T.parts Γ l} {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}
    (h : CDerOn Sg 𝓔 Ax R (.lab μ L t M)) : GenLab Sg Ax R (CDerOn Sg 𝓔 Ax R) μ L t M :=
  h.gen hS hI hE hE' trivial

/-- **(S6)**, both ways: with the rules `R`, the derivable typings are the conclusions of the
blocks. -/
theorem cDerOn_iff_gen (hS : ∀ c, c.isGen = true → R false c) (hI : ¬ R false .roInv)
    (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab) {j : CJudg T 𝓔} (hj : j.IsTy) :
    CDerOn Sg 𝓔 Ax R j ↔ CJudg.Gen Sg Ax R (CDerOn Sg 𝓔 Ax R) j :=
  ⟨fun h => h.gen hS hI hE hE' hj, CJudg.Gen.toOn hS⟩

end Ref

end SSA.RunOrder
