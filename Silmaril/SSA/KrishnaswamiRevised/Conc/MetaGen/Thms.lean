module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.MetaGen.Defs
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Conc.MetaGen

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaGen.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S}

theorem SubDRev.trans : {l : S.LTy} → {L M N : LTyR I Γ l} → SubDRev L M → SubDRev M N → SubDRev L N :=
  @SubDRev.proof_trans 𝔸 _ _ S W _ I Γ

theorem SubDRev.wk {A : S.Ty} {l : S.LTy} {L M : LTyR I Γ l} (h : SubDRev L M) :
    SubDRev (L.wk (A := A)) M.wk :=
  SubDRev.proof_wk h

variable {T : ThrModel I} {𝓔 : CEffAlgRev T} {Sg : Specs I} {Ax : CAx T}

/-- (F1): `≤` is kept by weakening. -/
theorem CEffAlgRev.le_wk {A : S.Ty} {P : CAssn T Γ} {ε ε' : 𝓔.E Γ} (h : 𝓔.le P ε ε') :
    𝓔.le (P.wk (A := A)) (𝓔.wk ε) (𝓔.wk ε') :=
  CEffAlgRev.proof_le_wk h

/-- forget-↓, to a mode below, for the derivations with a set of rules. -/
theorem CDerOnRev.toMode_reg {R : CRuleRev → Prop} (hf : R .forgetReg) {μ μ' : Mode} {l : S.LTy}
    {L : LTyR T.parts Γ l} {r : CTm T Γ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : CDerOnRev Sg 𝓔 Ax R (.reg μ L r P ε)) (hμ : Mode.Below μ' μ) :
    CDerOnRev Sg 𝓔 Ax R (.reg μ' L r P ε) :=
  CDerOnRev.proof_toMode_reg hf h hμ

theorem CDerOnRev.toMode_lab {R : CRuleRev → Prop} (hf : R .forgetLab) {μ μ' : Mode} {l k : S.LTy}
    {L : LTyR T.parts Γ l} {t : CTm T Γ l (.lab k)} {M : LTyR T.parts Γ k}
    (h : CDerOnRev Sg 𝓔 Ax R (.lab μ L t M)) (hμ : Mode.Below μ' μ) : CDerOnRev Sg 𝓔 Ax R (.lab μ' L t M) :=
  CDerOnRev.proof_toMode_lab hf h hμ

/-- The block after a rule, for a region: forget-↓, the narrowing of the stoup, `conseq` and
`sub-effect`. -/
theorem CDerOnRev.block_reg {R : CRuleRev → Prop} (hS : ∀ c, c.isGen = true → R c) {μ μ₀ : Mode}
    {l : S.LTy} {L L₀ : LTyR T.parts Γ l} {r : CTm T Γ l .reg} {P P₀ : CAssn T Γ} {ε ε₀ : 𝓔.E Γ}
    (h : CDerOnRev Sg 𝓔 Ax R (.reg μ₀ L₀ r P₀ ε₀)) (hμ : Mode.Below μ μ₀) (hL : SubDRev L L₀)
    (hP : P.Entails P₀) (hle : 𝓔.le P ε₀ ε) : CDerOnRev Sg 𝓔 Ax R (.reg μ L r P ε) :=
  CDerOnRev.proof_block_reg hS h hμ hL hP hle

/-- The block after a rule, for a label term: forget-↓, the narrowing of the stoup and `sub`. -/
theorem CDerOnRev.block_lab {R : CRuleRev → Prop} (hS : ∀ c, c.isGen = true → R c) {μ μ₀ : Mode}
    {l k : S.LTy} {L L₀ : LTyR T.parts Γ l} {t : CTm T Γ l (.lab k)} {M M₀ : LTyR T.parts Γ k}
    (h : CDerOnRev Sg 𝓔 Ax R (.lab μ₀ L₀ t M₀)) (hμ : Mode.Below μ μ₀) (hL : SubDRev L L₀)
    (hM : SubDRev M₀ M) : CDerOnRev Sg 𝓔 Ax R (.lab μ L t M) :=
  CDerOnRev.proof_block_lab hS h hμ hL hM

/-- `⊥`, then `sub-effect` and `conseq`: a region has every type that entails `⊥`. -/
theorem CDerOnRev.of_bot {R : CRuleRev → Prop} (hS : ∀ c, c.isGen = true → R c) {μ : Mode}
    {l : S.LTy} {L : LTyR T.parts Γ l} {r : CTm T Γ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (hP : P.Entails .bot) : CDerOnRev Sg 𝓔 Ax R (.reg μ L r P ε) :=
  CDerOnRev.proof_of_bot hS hP

section Closure

variable {R : CRuleRev → Prop} {X : CJudgRev T 𝓔 → Prop} {l k : S.LTy}

namespace GenRegRev

/-- `conseq` and `sub-effect` after the block.  The inequation is at the stronger assertion; it
goes to the leaves. -/
theorem subEffect {μ : Mode} {L : LTyR T.parts Γ l} {r : CTm T Γ l .reg} {P : CAssn T Γ}
    {ε : 𝓔.E Γ} (h : GenRegRev Sg Ax R X μ L r P ε) :
    ∀ {P' : CAssn T Γ} {ε' : 𝓔.E Γ}, P'.Entails P → 𝓔.le P' ε ε' → GenRegRev Sg Ax R X μ L r P' ε' :=
  @proof_subEffect 𝔸 _ _ S W _ I Γ T 𝓔 Sg Ax R X l μ L r P ε h

/-- `conseq` after the block. -/
theorem conseq {μ : Mode} {L : LTyR T.parts Γ l} {r : CTm T Γ l .reg} {P P' : CAssn T Γ}
    {ε : 𝓔.E Γ} (h : GenRegRev Sg Ax R X μ L r P ε) (hP : P'.Entails P) : GenRegRev Sg Ax R X μ L r P' ε :=
  proof_conseq h hP

/-- The narrowing of the stoup after the block. -/
theorem narrow {μ : Mode} {L : LTyR T.parts Γ l} {r : CTm T Γ l .reg} {P : CAssn T Γ}
    {ε : 𝓔.E Γ} (h : GenRegRev Sg Ax R X μ L r P ε) :
    ∀ {L' : LTyR T.parts Γ l}, SubDRev L' L → GenRegRev Sg Ax R X μ L' r P ε :=
  @proof_narrow 𝔸 _ _ S W _ I Γ T 𝓔 Sg Ax R X l μ L r P ε h

/-- forget-↓ after the block. -/
theorem toMode {μ : Mode} {L : LTyR T.parts Γ l} {r : CTm T Γ l .reg} {P : CAssn T Γ}
    {ε : 𝓔.E Γ} (h : GenRegRev Sg Ax R X μ L r P ε) :
    ∀ {μ' : Mode}, Mode.Below μ' μ → GenRegRev Sg Ax R X μ' L r P ε :=
  @proof_toMode 𝔸 _ _ S W _ I Γ T 𝓔 Sg Ax R X l μ L r P ε h

/-- More rules and more premises. -/
theorem mono {R' : CRuleRev → Prop} {Y : CJudgRev T 𝓔 → Prop} (hR : ∀ c, R c → R' c)
    (hX : ∀ j, X j → Y j) {μ : Mode} {L : LTyR T.parts Γ l} {r : CTm T Γ l .reg} {P : CAssn T Γ}
    {ε : 𝓔.E Γ} (h : GenRegRev Sg Ax R X μ L r P ε) : GenRegRev Sg Ax R' Y μ L r P ε :=
  proof_mono hR hX h

/-- The converse of generation: the block is derivable. -/
theorem toOn (hS : ∀ c, c.isGen = true → R c) {μ : Mode} {L : LTyR T.parts Γ l}
    {r : CTm T Γ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : GenRegRev Sg Ax R (CDerOnRev Sg 𝓔 Ax R) μ L r P ε) : CDerOnRev Sg 𝓔 Ax R (.reg μ L r P ε) :=
  proof_toOn hS h

end GenRegRev

namespace GenLabRev

/-- `sub` after the block. -/
theorem sub {μ : Mode} {L : LTyR T.parts Γ l} {t : CTm T Γ l (.lab k)} {M M' : LTyR T.parts Γ k}
    (h : GenLabRev Sg Ax R X μ L t M) (hM : SubDRev M M') : GenLabRev Sg Ax R X μ L t M' :=
  proof_sub h hM

/-- The narrowing of the stoup after the block. -/
theorem narrow {μ : Mode} {L : LTyR T.parts Γ l} {t : CTm T Γ l (.lab k)} {M : LTyR T.parts Γ k}
    (h : GenLabRev Sg Ax R X μ L t M) :
    ∀ {L' : LTyR T.parts Γ l}, SubDRev L' L → GenLabRev Sg Ax R X μ L' t M :=
  @proof_narrow 𝔸 _ _ S W _ I Γ T 𝓔 Sg Ax R X l k μ L t M h

/-- forget-↓ after the block. -/
theorem toMode {μ : Mode} {L : LTyR T.parts Γ l} {t : CTm T Γ l (.lab k)} {M : LTyR T.parts Γ k}
    (h : GenLabRev Sg Ax R X μ L t M) :
    ∀ {μ' : Mode}, Mode.Below μ' μ → GenLabRev Sg Ax R X μ' L t M :=
  @proof_toMode 𝔸 _ _ S W _ I Γ T 𝓔 Sg Ax R X l k μ L t M h

/-- More rules and more premises. -/
theorem mono {R' : CRuleRev → Prop} {Y : CJudgRev T 𝓔 → Prop} (hR : ∀ c, R c → R' c)
    (hX : ∀ j, X j → Y j) {μ : Mode} {L : LTyR T.parts Γ l} {t : CTm T Γ l (.lab k)}
    {M : LTyR T.parts Γ k} (h : GenLabRev Sg Ax R X μ L t M) : GenLabRev Sg Ax R' Y μ L t M :=
  proof_mono hR hX h

/-- The converse of generation: the block is derivable. -/
theorem toOn (hS : ∀ c, c.isGen = true → R c) {μ : Mode} {L : LTyR T.parts Γ l}
    {t : CTm T Γ l (.lab k)} {M : LTyR T.parts Γ k}
    (h : GenLabRev Sg Ax R (CDerOnRev Sg 𝓔 Ax R) μ L t M) : CDerOnRev Sg 𝓔 Ax R (.lab μ L t M) :=
  proof_toOn hS h

end GenLabRev

theorem CJudgRev.Gen.mono {R' : CRuleRev → Prop} {Y : CJudgRev T 𝓔 → Prop} (hR : ∀ c, R c → R' c)
    (hX : ∀ j, X j → Y j) {j : CJudgRev T 𝓔} (h : j.Gen Sg Ax R X) : j.Gen Sg Ax R' Y :=
  CJudgRev.Gen.proof_mono hR hX h

theorem CJudgRev.Gen.toOn (hS : ∀ c, c.isGen = true → R c) {j : CJudgRev T 𝓔}
    (h : j.Gen Sg Ax R (CDerOnRev Sg 𝓔 Ax R)) : CDerOnRev Sg 𝓔 Ax R j :=
  CJudgRev.Gen.proof_toOn hS h

end Closure

variable {R : CRuleRev → Prop}

/-- Generation, for a set of rules without `frame`, `then`, `ro-inv` and `eq-effect`: by induction
on the derivation.  The rule of a former is a leaf; a structural rule is added to the block. -/
theorem CDerOnRev.gen_of_noFrame
    (hR : ∀ c, R c → c ≠ .frameReg ∧ c ≠ .frameLab ∧ c ≠ .thenReg ∧ c ≠ .thenLab ∧ c ≠ .roInv ∧
      c ≠ .eqEffectReg ∧ c ≠ .eqEffectLab)
    {j : CJudgRev T 𝓔} (h : CDerOnRev Sg 𝓔 Ax R j) : j.Gen Sg Ax R (CDerOnRev Sg 𝓔 Ax R) :=
  CDerOnRev.proof_gen_of_noFrame hR h

/-- **(S6) Generation.**  With a set of rules that has the structural rules of the block and
neither `ro-inv` nor `eq-effect`, a derivable typing is the conclusion of the block of structural
rules after instances of the rule of its former, whose premises are derivable.  By (S5) and (S13)
the rules `frame` and `then` are first taken out of the derivation; a typing without `eq-effect`
has no equation in its derivation, so nothing is asked of the laws. -/
theorem CDerOnRev.gen (hS : ∀ c, c.isGen = true → R c) (hI : ¬ R .roInv) (hE : ¬ R .eqEffectReg)
    (hE' : ¬ R .eqEffectLab) {j : CJudgRev T 𝓔} (h : CDerOnRev Sg 𝓔 Ax R j) (hj : j.IsTy) :
    j.Gen Sg Ax R (CDerOnRev Sg 𝓔 Ax R) :=
  CDerOnRev.proof_gen hS hI hE hE' h hj

/-- **(S6)**, for a region. -/
theorem CDerOnRev.gen_reg (hS : ∀ c, c.isGen = true → R c) (hI : ¬ R .roInv)
    (hE : ¬ R .eqEffectReg) (hE' : ¬ R .eqEffectLab) {μ : Mode} {l : S.LTy}
    {L : LTyR T.parts Γ l} {r : CTm T Γ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : CDerOnRev Sg 𝓔 Ax R (.reg μ L r P ε)) : GenRegRev Sg Ax R (CDerOnRev Sg 𝓔 Ax R) μ L r P ε :=
  h.gen hS hI hE hE' trivial

/-- **(S6)**, for a label term. -/
theorem CDerOnRev.gen_lab (hS : ∀ c, c.isGen = true → R c) (hI : ¬ R .roInv)
    (hE : ¬ R .eqEffectReg) (hE' : ¬ R .eqEffectLab) {μ : Mode} {l k : S.LTy}
    {L : LTyR T.parts Γ l} {t : CTm T Γ l (.lab k)} {M : LTyR T.parts Γ k}
    (h : CDerOnRev Sg 𝓔 Ax R (.lab μ L t M)) : GenLabRev Sg Ax R (CDerOnRev Sg 𝓔 Ax R) μ L t M :=
  h.gen hS hI hE hE' trivial

theorem CRuleRev.noRoInv_of_isGen (c : CRuleRev) (h : c.isGen = true) : CRuleRev.NoRoInv c := by
  refine ⟨?_, ?_, ?_⟩ <;> (rintro rfl; exact absurd h (by decide))

theorem CRuleRev.not_noRoInv : ¬ CRuleRev.NoRoInv .roInv := fun h => h.1 rfl

/-- **(S6)**, both ways: with the rules `R`, the derivable typings are the conclusions of the
blocks. -/
theorem cDerOn_iff_genRev (hS : ∀ c, c.isGen = true → R c) (hI : ¬ R .roInv)
    (hE : ¬ R .eqEffectReg) (hE' : ¬ R .eqEffectLab) {j : CJudgRev T 𝓔} (hj : j.IsTy) :
    CDerOnRev Sg 𝓔 Ax R j ↔ j.Gen Sg Ax R (CDerOnRev Sg 𝓔 Ax R) :=
  ⟨fun h => h.gen hS hI hE hE' hj, CJudgRev.Gen.toOn hS⟩

end Ref

end SSA
