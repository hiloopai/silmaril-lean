module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.MetaGen.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Conc.MetaGen

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaGen.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {Γ : Ctx S}

theorem SubDD16.trans : {l : S.LTy} → {L M N : LTyRD16 I Γ l} → SubDD16 L M → SubDD16 M N → SubDD16 L N :=
  @SubDD16.proof_trans 𝔸 _ _ S W _ I Γ

theorem SubDD16.wk {A : S.Ty} {l : S.LTy} {L M : LTyRD16 I Γ l} (h : SubDD16 L M) :
    SubDD16 (L.wk (A := A)) M.wk :=
  SubDD16.proof_wk h

variable {T : ThrModelD16 I} {𝓔 : CEffAlgD16 T} {Sg : SpecsD16 I} {Ax : CAxD16 T}

/-- (F1): `≤` is kept by weakening. -/
theorem CEffAlgD16.le_wk {A : S.Ty} {P : CAssnD16 T Γ} {ε ε' : 𝓔.E Γ} (h : 𝓔.le P ε ε') :
    𝓔.le (P.wk (A := A)) (𝓔.wk ε) (𝓔.wk ε') :=
  CEffAlgD16.proof_le_wk h

/-- The block after a rule, for a region: forget-↓, the narrowing of the stoup, `conseq` and
`sub-effect`. -/
theorem CDerOnD16.block_reg {R : Bool → CRuleD16 → Prop} (hS : ∀ c, c.isGen = true → R false c)
    {μ μ₀ : Mode}
    {l : S.LTy} {L L₀ : LTyRD16 T.parts Γ l} {r : CTmD16 T Γ l .reg} {P P₀ : CAssnD16 T Γ} {ε ε₀ : 𝓔.E Γ}
    (h : CDerOnD16 Sg 𝓔 Ax R (.reg μ₀ L₀ r P₀ ε₀)) (hμ : Mode.Below μ μ₀) (hL : SubDD16 L L₀)
    (hP : P.Entails P₀) (hle : 𝓔.le P ε₀ ε) : CDerOnD16 Sg 𝓔 Ax R (.reg μ L r P ε) :=
  CDerOnD16.proof_block_reg hS h hμ hL hP hle

/-- The block after a rule, for a label term: forget-↓, the narrowing of the stoup and `sub`. -/
theorem CDerOnD16.block_lab {R : Bool → CRuleD16 → Prop} (hS : ∀ c, c.isGen = true → R false c)
    {μ μ₀ : Mode}
    {l k : S.LTy} {L L₀ : LTyRD16 T.parts Γ l} {t : CTmD16 T Γ l (.lab k)} {M M₀ : LTyRD16 T.parts Γ k}
    (h : CDerOnD16 Sg 𝓔 Ax R (.lab μ₀ L₀ t M₀)) (hμ : Mode.Below μ μ₀) (hL : SubDD16 L L₀)
    (hM : SubDD16 M₀ M) : CDerOnD16 Sg 𝓔 Ax R (.lab μ L t M) :=
  CDerOnD16.proof_block_lab hS h hμ hL hM

/-- `⊥`, then `sub-effect` and `conseq`: a region has every type that entails `⊥`. -/
theorem CDerOnD16.of_bot {R : Bool → CRuleD16 → Prop} (hS : ∀ c, c.isGen = true → R false c) {μ : Mode}
    {l : S.LTy} {L : LTyRD16 T.parts Γ l} {r : CTmD16 T Γ l .reg} {P : CAssnD16 T Γ} {ε : 𝓔.E Γ}
    (hP : P.Entails .bot) : CDerOnD16 Sg 𝓔 Ax R (.reg μ L r P ε) :=
  CDerOnD16.proof_of_bot hS hP

section Closure

variable {R : Bool → CRuleD16 → Prop} {X : CJudgD16 T 𝓔 → Prop} {l k : S.LTy}

namespace GenRegD16

/-- `conseq` and `sub-effect` after the block.  The inequation is at the stronger assertion; it
goes to the leaves. -/
theorem subEffect {μ : Mode} {L : LTyRD16 T.parts Γ l} {r : CTmD16 T Γ l .reg} {P : CAssnD16 T Γ}
    {ε : 𝓔.E Γ} (h : GenRegD16 Sg Ax R X μ L r P ε) :
    ∀ {P' : CAssnD16 T Γ} {ε' : 𝓔.E Γ}, P'.Entails P → 𝓔.le P' ε ε' → GenRegD16 Sg Ax R X μ L r P' ε' :=
  @proof_subEffect 𝔸 _ _ S W _ I Γ T 𝓔 Sg Ax R X l μ L r P ε h

/-- `conseq` after the block. -/
theorem conseq {μ : Mode} {L : LTyRD16 T.parts Γ l} {r : CTmD16 T Γ l .reg} {P P' : CAssnD16 T Γ}
    {ε : 𝓔.E Γ} (h : GenRegD16 Sg Ax R X μ L r P ε) (hP : P'.Entails P) : GenRegD16 Sg Ax R X μ L r P' ε :=
  proof_conseq h hP

/-- The narrowing of the stoup after the block. -/
theorem narrow {μ : Mode} {L : LTyRD16 T.parts Γ l} {r : CTmD16 T Γ l .reg} {P : CAssnD16 T Γ}
    {ε : 𝓔.E Γ} (h : GenRegD16 Sg Ax R X μ L r P ε) :
    ∀ {L' : LTyRD16 T.parts Γ l}, SubDD16 L' L → GenRegD16 Sg Ax R X μ L' r P ε :=
  @proof_narrow 𝔸 _ _ S W _ I Γ T 𝓔 Sg Ax R X l μ L r P ε h

/-- forget-↓ after the block. -/
theorem toMode {μ : Mode} {L : LTyRD16 T.parts Γ l} {r : CTmD16 T Γ l .reg} {P : CAssnD16 T Γ}
    {ε : 𝓔.E Γ} (h : GenRegD16 Sg Ax R X μ L r P ε) :
    ∀ {μ' : Mode}, Mode.Below μ' μ → GenRegD16 Sg Ax R X μ' L r P ε :=
  @proof_toMode 𝔸 _ _ S W _ I Γ T 𝓔 Sg Ax R X l μ L r P ε h

/-- More rules and more premises. -/
theorem mono {R' : Bool → CRuleD16 → Prop} {Y : CJudgD16 T 𝓔 → Prop} (hR : ∀ b c, R b c → R' b c)
    (hX : ∀ j, X j → Y j) {μ : Mode} {L : LTyRD16 T.parts Γ l} {r : CTmD16 T Γ l .reg} {P : CAssnD16 T Γ}
    {ε : 𝓔.E Γ} (h : GenRegD16 Sg Ax R X μ L r P ε) : GenRegD16 Sg Ax R' Y μ L r P ε :=
  proof_mono hR hX h

/-- The converse of generation: the block is derivable. -/
theorem toOn (hS : ∀ c, c.isGen = true → R false c) {μ : Mode} {L : LTyRD16 T.parts Γ l}
    {r : CTmD16 T Γ l .reg} {P : CAssnD16 T Γ} {ε : 𝓔.E Γ}
    (h : GenRegD16 Sg Ax R (CDerOnD16 Sg 𝓔 Ax R) μ L r P ε) : CDerOnD16 Sg 𝓔 Ax R (.reg μ L r P ε) :=
  proof_toOn hS h

end GenRegD16

namespace GenLabD16

/-- `sub` after the block. -/
theorem sub {μ : Mode} {L : LTyRD16 T.parts Γ l} {t : CTmD16 T Γ l (.lab k)} {M M' : LTyRD16 T.parts Γ k}
    (h : GenLabD16 Sg Ax R X μ L t M) (hM : SubDD16 M M') : GenLabD16 Sg Ax R X μ L t M' :=
  proof_sub h hM

/-- The narrowing of the stoup after the block. -/
theorem narrow {μ : Mode} {L : LTyRD16 T.parts Γ l} {t : CTmD16 T Γ l (.lab k)} {M : LTyRD16 T.parts Γ k}
    (h : GenLabD16 Sg Ax R X μ L t M) :
    ∀ {L' : LTyRD16 T.parts Γ l}, SubDD16 L' L → GenLabD16 Sg Ax R X μ L' t M :=
  @proof_narrow 𝔸 _ _ S W _ I Γ T 𝓔 Sg Ax R X l k μ L t M h

/-- forget-↓ after the block. -/
theorem toMode {μ : Mode} {L : LTyRD16 T.parts Γ l} {t : CTmD16 T Γ l (.lab k)} {M : LTyRD16 T.parts Γ k}
    (h : GenLabD16 Sg Ax R X μ L t M) :
    ∀ {μ' : Mode}, Mode.Below μ' μ → GenLabD16 Sg Ax R X μ' L t M :=
  @proof_toMode 𝔸 _ _ S W _ I Γ T 𝓔 Sg Ax R X l k μ L t M h

/-- More rules and more premises. -/
theorem mono {R' : Bool → CRuleD16 → Prop} {Y : CJudgD16 T 𝓔 → Prop} (hR : ∀ b c, R b c → R' b c)
    (hX : ∀ j, X j → Y j) {μ : Mode} {L : LTyRD16 T.parts Γ l} {t : CTmD16 T Γ l (.lab k)}
    {M : LTyRD16 T.parts Γ k} (h : GenLabD16 Sg Ax R X μ L t M) : GenLabD16 Sg Ax R' Y μ L t M :=
  proof_mono hR hX h

/-- The converse of generation: the block is derivable. -/
theorem toOn (hS : ∀ c, c.isGen = true → R false c) {μ : Mode} {L : LTyRD16 T.parts Γ l}
    {t : CTmD16 T Γ l (.lab k)} {M : LTyRD16 T.parts Γ k}
    (h : GenLabD16 Sg Ax R (CDerOnD16 Sg 𝓔 Ax R) μ L t M) : CDerOnD16 Sg 𝓔 Ax R (.lab μ L t M) :=
  proof_toOn hS h

end GenLabD16

theorem CJudgD16.Gen.mono {R' : Bool → CRuleD16 → Prop} {Y : CJudgD16 T 𝓔 → Prop}
    (hR : ∀ b c, R b c → R' b c)
    (hX : ∀ j, X j → Y j) {j : CJudgD16 T 𝓔} (h : j.Gen Sg Ax R X) : j.Gen Sg Ax R' Y :=
  CJudgD16.Gen.proof_mono hR hX h

theorem CJudgD16.Gen.toOn (hS : ∀ c, c.isGen = true → R false c) {j : CJudgD16 T 𝓔}
    (h : j.Gen Sg Ax R (CDerOnD16 Sg 𝓔 Ax R)) : CDerOnD16 Sg 𝓔 Ax R j :=
  CJudgD16.Gen.proof_toOn hS h

end Closure

variable {R : Bool → CRuleD16 → Prop}

/-- Generation, for a set of rules without `frame`, `then`, `ro-inv` and `eq-effect`: by induction
on the derivation.  The rule of a former is a leaf; a structural rule is added to the block. -/
theorem CDerOnD16.gen_of_noFrame
    (hR : ∀ c, R false c → c ≠ .frameReg ∧ c ≠ .frameLab ∧ c ≠ .thenReg ∧ c ≠ .thenLab ∧
      c ≠ .roInv ∧ c ≠ .eqEffectReg ∧ c ≠ .eqEffectLab)
    {j : CJudgD16 T 𝓔} (h : CDerOnD16 Sg 𝓔 Ax R j) : j.Gen Sg Ax R (CDerOnD16 Sg 𝓔 Ax R) :=
  CDerOnD16.proof_gen_of_noFrame hR h

/-- **(S6) Generation.**  With a set of rules that has the structural rules of the block and
neither `ro-inv` nor `eq-effect`, a derivable typing is the conclusion of the block of structural
rules after instances of the rule of its former, whose premises are derivable.  By (S5) and (S13)
the rules `frame` and `then` are first taken out of the derivation; a typing without `eq-effect`
has no equation in its derivation, so nothing is asked of the laws. -/
theorem CDerOnD16.gen (hS : ∀ c, c.isGen = true → R false c) (hI : ¬ R false .roInv)
    (hE : ¬ R false .eqEffectReg)
    (hE' : ¬ R false .eqEffectLab) {j : CJudgD16 T 𝓔} (h : CDerOnD16 Sg 𝓔 Ax R j) (hj : j.IsTy) :
    j.Gen Sg Ax R (CDerOnD16 Sg 𝓔 Ax R) :=
  CDerOnD16.proof_gen hS hI hE hE' h hj

/-- **(S6)**, for a region. -/
theorem CDerOnD16.gen_reg (hS : ∀ c, c.isGen = true → R false c) (hI : ¬ R false .roInv)
    (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab) {μ : Mode} {l : S.LTy}
    {L : LTyRD16 T.parts Γ l} {r : CTmD16 T Γ l .reg} {P : CAssnD16 T Γ} {ε : 𝓔.E Γ}
    (h : CDerOnD16 Sg 𝓔 Ax R (.reg μ L r P ε)) : GenRegD16 Sg Ax R (CDerOnD16 Sg 𝓔 Ax R) μ L r P ε :=
  h.gen hS hI hE hE' trivial

/-- **(S6)**, for a label term. -/
theorem CDerOnD16.gen_lab (hS : ∀ c, c.isGen = true → R false c) (hI : ¬ R false .roInv)
    (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab) {μ : Mode} {l k : S.LTy}
    {L : LTyRD16 T.parts Γ l} {t : CTmD16 T Γ l (.lab k)} {M : LTyRD16 T.parts Γ k}
    (h : CDerOnD16 Sg 𝓔 Ax R (.lab μ L t M)) : GenLabD16 Sg Ax R (CDerOnD16 Sg 𝓔 Ax R) μ L t M :=
  h.gen hS hI hE hE' trivial

theorem CRuleD16.noRoInv_of_isGen (c : CRuleD16) (h : c.isGen = true) : CRuleD16.NoRoInv c := by
  refine ⟨?_, ?_, ?_⟩ <;> (rintro rfl; exact absurd h (by decide))

theorem CRuleD16.not_noRoInv : ¬ CRuleD16.NoRoInv .roInv := fun h => h.1 rfl

/-- The rules but `ro-inv` and `eq-effect` have the rules of the partial mode beside those of the
total mode. -/
theorem CRuleD16.hasPart_noRoInv : CRuleD16.HasPart fun _ => CRuleD16.NoRoInv :=
  ⟨fun _ => ⟨by decide, by decide, by decide⟩, fun _ => ⟨by decide, by decide, by decide⟩,
    fun _ => ⟨by decide, by decide, by decide⟩⟩

/-- **(S6)**, both ways: with the rules `R`, the derivable typings are the conclusions of the
blocks. -/
theorem cDerOn_iff_genD16 (hS : ∀ c, c.isGen = true → R false c) (hI : ¬ R false .roInv)
    (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab) {j : CJudgD16 T 𝓔} (hj : j.IsTy) :
    CDerOnD16 Sg 𝓔 Ax R j ↔ j.Gen Sg Ax R (CDerOnD16 Sg 𝓔 Ax R) :=
  ⟨fun h => h.gen hS hI hE hE' hj, CJudgD16.Gen.toOn hS⟩

end Ref

end SSA
