module

public import Silmaril.SSA.Krishnaswami.Conc.MetaGen.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Conc.MetaGen

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaGen.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S}

variable {T : ThrModel I} {𝓔 : CEffAlg T} {Sg : Specs I} {Ax : CAx T}

/-- forget-↓, to a mode below, for the derivations with a set of rules. -/
theorem CDerOn.toMode_reg {R : CRule → Prop} (hf : R .forgetReg) {μ μ' : Mode} {l : S.LTy}
    {L : LTyR T.parts Γ l} {r : CTm T Γ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : CDerOn Sg 𝓔 Ax R (.reg μ L r P ε)) (hμ : Mode.Below μ' μ) :
    CDerOn Sg 𝓔 Ax R (.reg μ' L r P ε) :=
  CDerOn.proof_toMode_reg hf h hμ

theorem CDerOn.toMode_lab {R : CRule → Prop} (hf : R .forgetLab) {μ μ' : Mode} {l k : S.LTy}
    {L : LTyR T.parts Γ l} {t : CTm T Γ l (.lab k)} {M : LTyR T.parts Γ k}
    (h : CDerOn Sg 𝓔 Ax R (.lab μ L t M)) (hμ : Mode.Below μ' μ) : CDerOn Sg 𝓔 Ax R (.lab μ' L t M) :=
  CDerOn.proof_toMode_lab hf h hμ

/-- The block after a rule, for a region: forget-↓, the narrowing of the stoup, `conseq` and
`sub-effect`. -/
theorem CDerOn.block_reg {R : CRule → Prop} (hS : ∀ c, c.isGen = true → R c) {μ μ₀ : Mode}
    {l : S.LTy} {L L₀ : LTyR T.parts Γ l} {r : CTm T Γ l .reg} {P P₀ : CAssn T Γ} {ε ε₀ : 𝓔.E Γ}
    (h : CDerOn Sg 𝓔 Ax R (.reg μ₀ L₀ r P₀ ε₀)) (hμ : Mode.Below μ μ₀) (hL : SubD L L₀)
    (hP : P.Entails P₀) (hle : 𝓔.le P ε₀ ε) : CDerOn Sg 𝓔 Ax R (.reg μ L r P ε) :=
  CDerOn.proof_block_reg hS h hμ hL hP hle

/-- The block after a rule, for a label term: forget-↓, the narrowing of the stoup and `sub`. -/
theorem CDerOn.block_lab {R : CRule → Prop} (hS : ∀ c, c.isGen = true → R c) {μ μ₀ : Mode}
    {l k : S.LTy} {L L₀ : LTyR T.parts Γ l} {t : CTm T Γ l (.lab k)} {M M₀ : LTyR T.parts Γ k}
    (h : CDerOn Sg 𝓔 Ax R (.lab μ₀ L₀ t M₀)) (hμ : Mode.Below μ μ₀) (hL : SubD L L₀)
    (hM : SubD M₀ M) : CDerOn Sg 𝓔 Ax R (.lab μ L t M) :=
  CDerOn.proof_block_lab hS h hμ hL hM

/-- `⊥`, then `sub-effect` and `conseq`: a region has every type that entails `⊥`. -/
theorem CDerOn.of_bot {R : CRule → Prop} (hS : ∀ c, c.isGen = true → R c) {μ : Mode}
    {l : S.LTy} {L : LTyR T.parts Γ l} {r : CTm T Γ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (hP : P.Entails .bot) : CDerOn Sg 𝓔 Ax R (.reg μ L r P ε) :=
  CDerOn.proof_of_bot hS hP

section Closure

variable {R : CRule → Prop} {X : CJudg T 𝓔 → Prop} {l k : S.LTy}

namespace GenReg

/-- `conseq` and `sub-effect` after the block.  The inequation is at the stronger assertion; it
goes to the leaves. -/
theorem subEffect {μ : Mode} {L : LTyR T.parts Γ l} {r : CTm T Γ l .reg} {P : CAssn T Γ}
    {ε : 𝓔.E Γ} (h : GenReg Sg Ax R X μ L r P ε) :
    ∀ {P' : CAssn T Γ} {ε' : 𝓔.E Γ}, P'.Entails P → 𝓔.le P' ε ε' → GenReg Sg Ax R X μ L r P' ε' :=
  @proof_subEffect 𝔸 _ _ S W _ I Γ T 𝓔 Sg Ax R X l μ L r P ε h

/-- `conseq` after the block. -/
theorem conseq {μ : Mode} {L : LTyR T.parts Γ l} {r : CTm T Γ l .reg} {P P' : CAssn T Γ}
    {ε : 𝓔.E Γ} (h : GenReg Sg Ax R X μ L r P ε) (hP : P'.Entails P) : GenReg Sg Ax R X μ L r P' ε :=
  proof_conseq h hP

/-- The narrowing of the stoup after the block. -/
theorem narrow {μ : Mode} {L : LTyR T.parts Γ l} {r : CTm T Γ l .reg} {P : CAssn T Γ}
    {ε : 𝓔.E Γ} (h : GenReg Sg Ax R X μ L r P ε) :
    ∀ {L' : LTyR T.parts Γ l}, SubD L' L → GenReg Sg Ax R X μ L' r P ε :=
  @proof_narrow 𝔸 _ _ S W _ I Γ T 𝓔 Sg Ax R X l μ L r P ε h

/-- forget-↓ after the block. -/
theorem toMode {μ : Mode} {L : LTyR T.parts Γ l} {r : CTm T Γ l .reg} {P : CAssn T Γ}
    {ε : 𝓔.E Γ} (h : GenReg Sg Ax R X μ L r P ε) :
    ∀ {μ' : Mode}, Mode.Below μ' μ → GenReg Sg Ax R X μ' L r P ε :=
  @proof_toMode 𝔸 _ _ S W _ I Γ T 𝓔 Sg Ax R X l μ L r P ε h

/-- More rules and more premises. -/
theorem mono {R' : CRule → Prop} {Y : CJudg T 𝓔 → Prop} (hR : ∀ c, R c → R' c)
    (hX : ∀ j, X j → Y j) {μ : Mode} {L : LTyR T.parts Γ l} {r : CTm T Γ l .reg} {P : CAssn T Γ}
    {ε : 𝓔.E Γ} (h : GenReg Sg Ax R X μ L r P ε) : GenReg Sg Ax R' Y μ L r P ε :=
  proof_mono hR hX h

/-- The converse of generation: the block is derivable. -/
theorem toOn (hS : ∀ c, c.isGen = true → R c) {μ : Mode} {L : LTyR T.parts Γ l}
    {r : CTm T Γ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : GenReg Sg Ax R (CDerOn Sg 𝓔 Ax R) μ L r P ε) : CDerOn Sg 𝓔 Ax R (.reg μ L r P ε) :=
  proof_toOn hS h

end GenReg

namespace GenLab

/-- `sub` after the block. -/
theorem sub {μ : Mode} {L : LTyR T.parts Γ l} {t : CTm T Γ l (.lab k)} {M M' : LTyR T.parts Γ k}
    (h : GenLab Sg Ax R X μ L t M) (hM : SubD M M') : GenLab Sg Ax R X μ L t M' :=
  proof_sub h hM

/-- The narrowing of the stoup after the block. -/
theorem narrow {μ : Mode} {L : LTyR T.parts Γ l} {t : CTm T Γ l (.lab k)} {M : LTyR T.parts Γ k}
    (h : GenLab Sg Ax R X μ L t M) :
    ∀ {L' : LTyR T.parts Γ l}, SubD L' L → GenLab Sg Ax R X μ L' t M :=
  @proof_narrow 𝔸 _ _ S W _ I Γ T 𝓔 Sg Ax R X l k μ L t M h

/-- forget-↓ after the block. -/
theorem toMode {μ : Mode} {L : LTyR T.parts Γ l} {t : CTm T Γ l (.lab k)} {M : LTyR T.parts Γ k}
    (h : GenLab Sg Ax R X μ L t M) :
    ∀ {μ' : Mode}, Mode.Below μ' μ → GenLab Sg Ax R X μ' L t M :=
  @proof_toMode 𝔸 _ _ S W _ I Γ T 𝓔 Sg Ax R X l k μ L t M h

/-- More rules and more premises. -/
theorem mono {R' : CRule → Prop} {Y : CJudg T 𝓔 → Prop} (hR : ∀ c, R c → R' c)
    (hX : ∀ j, X j → Y j) {μ : Mode} {L : LTyR T.parts Γ l} {t : CTm T Γ l (.lab k)}
    {M : LTyR T.parts Γ k} (h : GenLab Sg Ax R X μ L t M) : GenLab Sg Ax R' Y μ L t M :=
  proof_mono hR hX h

/-- The converse of generation: the block is derivable. -/
theorem toOn (hS : ∀ c, c.isGen = true → R c) {μ : Mode} {L : LTyR T.parts Γ l}
    {t : CTm T Γ l (.lab k)} {M : LTyR T.parts Γ k}
    (h : GenLab Sg Ax R (CDerOn Sg 𝓔 Ax R) μ L t M) : CDerOn Sg 𝓔 Ax R (.lab μ L t M) :=
  proof_toOn hS h

end GenLab

theorem CJudg.Gen.mono {R' : CRule → Prop} {Y : CJudg T 𝓔 → Prop} (hR : ∀ c, R c → R' c)
    (hX : ∀ j, X j → Y j) {j : CJudg T 𝓔} (h : j.Gen Sg Ax R X) : j.Gen Sg Ax R' Y :=
  CJudg.Gen.proof_mono hR hX h

theorem CJudg.Gen.toOn (hS : ∀ c, c.isGen = true → R c) {j : CJudg T 𝓔}
    (h : j.Gen Sg Ax R (CDerOn Sg 𝓔 Ax R)) : CDerOn Sg 𝓔 Ax R j :=
  CJudg.Gen.proof_toOn hS h

end Closure

variable {R : CRule → Prop}

/-- Generation, for a set of rules without `frame`, `then`, `ro-inv` and `eq-effect`: by induction
on the derivation.  The rule of a former is a leaf; a structural rule is added to the block. -/
theorem CDerOn.gen_of_noFrame
    (hR : ∀ c, R c → c ≠ .frameReg ∧ c ≠ .frameLab ∧ c ≠ .thenReg ∧ c ≠ .thenLab ∧ c ≠ .roInv ∧
      c ≠ .eqEffectReg ∧ c ≠ .eqEffectLab)
    {j : CJudg T 𝓔} (h : CDerOn Sg 𝓔 Ax R j) : j.Gen Sg Ax R (CDerOn Sg 𝓔 Ax R) :=
  CDerOn.proof_gen_of_noFrame hR h

/-- **(S6) Generation.**  With a set of rules that has the structural rules of the block and
neither `ro-inv` nor `eq-effect`, a derivable typing is the conclusion of the block of structural
rules after instances of the rule of its former, whose premises are derivable.  By (S5) and (S13)
the rules `frame` and `then` are first taken out of the derivation; a typing without `eq-effect`
has no equation in its derivation, so nothing is asked of the laws. -/
theorem CDerOn.gen (hS : ∀ c, c.isGen = true → R c) (hI : ¬ R .roInv) (hE : ¬ R .eqEffectReg)
    (hE' : ¬ R .eqEffectLab) {j : CJudg T 𝓔} (h : CDerOn Sg 𝓔 Ax R j) (hj : j.IsTy) :
    j.Gen Sg Ax R (CDerOn Sg 𝓔 Ax R) :=
  CDerOn.proof_gen hS hI hE hE' h hj

/-- **(S6)**, for a region. -/
theorem CDerOn.gen_reg (hS : ∀ c, c.isGen = true → R c) (hI : ¬ R .roInv)
    (hE : ¬ R .eqEffectReg) (hE' : ¬ R .eqEffectLab) {μ : Mode} {l : S.LTy}
    {L : LTyR T.parts Γ l} {r : CTm T Γ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : CDerOn Sg 𝓔 Ax R (.reg μ L r P ε)) : GenReg Sg Ax R (CDerOn Sg 𝓔 Ax R) μ L r P ε :=
  h.gen hS hI hE hE' trivial

/-- **(S6)**, for a label term. -/
theorem CDerOn.gen_lab (hS : ∀ c, c.isGen = true → R c) (hI : ¬ R .roInv)
    (hE : ¬ R .eqEffectReg) (hE' : ¬ R .eqEffectLab) {μ : Mode} {l k : S.LTy}
    {L : LTyR T.parts Γ l} {t : CTm T Γ l (.lab k)} {M : LTyR T.parts Γ k}
    (h : CDerOn Sg 𝓔 Ax R (.lab μ L t M)) : GenLab Sg Ax R (CDerOn Sg 𝓔 Ax R) μ L t M :=
  h.gen hS hI hE hE' trivial

theorem CRule.noRoInv_of_isGen (c : CRule) (h : c.isGen = true) : CRule.NoRoInv c := by
  refine ⟨?_, ?_, ?_⟩ <;> (rintro rfl; exact absurd h (by decide))

theorem CRule.not_noRoInv : ¬ CRule.NoRoInv .roInv := fun h => h.1 rfl

/-- **(S6)**, both ways: with the rules `R`, the derivable typings are the conclusions of the
blocks. -/
theorem cDerOn_iff_gen (hS : ∀ c, c.isGen = true → R c) (hI : ¬ R .roInv)
    (hE : ¬ R .eqEffectReg) (hE' : ¬ R .eqEffectLab) {j : CJudg T 𝓔} (hj : j.IsTy) :
    CDerOn Sg 𝓔 Ax R j ↔ j.Gen Sg Ax R (CDerOn Sg 𝓔 Ax R) :=
  ⟨fun h => h.gen hS hI hE hE' hj, CJudg.Gen.toOn hS⟩

end Ref

end SSA
