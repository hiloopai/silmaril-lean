module

public import Silmaril.SSA.KrishnaswamiValidity.Conc.MetaGen.Defs
import Silmaril.Proofs.SSA.KrishnaswamiValidity.Conc.MetaGen

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaGen.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {Γ : Ctx S} {ξ : Comp Γ}

variable {T : ThrModelD16 I} {𝓔 : Graded.CEffAlg T} {Sg : SpecsD16 I} {Ax : CAx9BA T}

section Closure

variable {R : Bool → CRuleD16 → Prop} {X : Graded.CJudg T 𝓔 → Prop} {l k : S.LTy}

namespace Graded.GenReg

/-- `conseq` and `sub-effect` after the block.  The inequation is at the stronger assertion; it
goes to the leaves. -/
theorem subEffect {μ : Mode} {L : LTyRD16 T.parts Γ l} {r : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ}
    {ε : 𝓔.E Γ} (h : Graded.GenReg Sg Ax R X μ L r P ε) :
    ∀ {P' : CAssnD16 T Γ} {ε' : 𝓔.E Γ}, P'.Entails P → 𝓔.le P' ε ε' → Graded.GenReg Sg Ax R X μ L r P' ε' :=
  @proof_subEffect 𝔸 _ _ S W _ I Γ ξ T 𝓔 Sg Ax R X l μ L r P ε h

/-- `conseq` after the block. -/
theorem conseq {μ : Mode} {L : LTyRD16 T.parts Γ l} {r : CTm9BA T Γ ξ l .reg} {P P' : CAssnD16 T Γ}
    {ε : 𝓔.E Γ} (h : Graded.GenReg Sg Ax R X μ L r P ε) (hP : P'.Entails P) : Graded.GenReg Sg Ax R X μ L r P' ε :=
  proof_conseq h hP

/-- The narrowing of the stoup after the block. -/
theorem narrow {μ : Mode} {L : LTyRD16 T.parts Γ l} {r : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ}
    {ε : 𝓔.E Γ} (h : Graded.GenReg Sg Ax R X μ L r P ε) :
    ∀ {L' : LTyRD16 T.parts Γ l}, SubDD16 L' L → Graded.GenReg Sg Ax R X μ L' r P ε :=
  @proof_narrow 𝔸 _ _ S W _ I Γ ξ T 𝓔 Sg Ax R X l μ L r P ε h

/-- forget-↓ after the block. -/
theorem toMode {μ : Mode} {L : LTyRD16 T.parts Γ l} {r : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ}
    {ε : 𝓔.E Γ} (h : Graded.GenReg Sg Ax R X μ L r P ε) :
    ∀ {μ' : Mode}, Mode.Below μ' μ → Graded.GenReg Sg Ax R X μ' L r P ε :=
  @proof_toMode 𝔸 _ _ S W _ I Γ ξ T 𝓔 Sg Ax R X l μ L r P ε h

/-- More rules and more premises. -/
theorem mono {R' : Bool → CRuleD16 → Prop} {Y : Graded.CJudg T 𝓔 → Prop} (hR : ∀ b c, R b c → R' b c)
    (hX : ∀ j, X j → Y j) {μ : Mode} {L : LTyRD16 T.parts Γ l} {r : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ}
    {ε : 𝓔.E Γ} (h : Graded.GenReg Sg Ax R X μ L r P ε) : Graded.GenReg Sg Ax R' Y μ L r P ε :=
  proof_mono hR hX h

/-- The converse of generation: the block is derivable. -/
theorem toOn (hS : ∀ c, c.isGen = true → R false c) {μ : Mode} {L : LTyRD16 T.parts Γ l}
    {r : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ} {ε : 𝓔.E Γ}
    (h : Graded.GenReg Sg Ax R (Graded.CDerOn Sg 𝓔 Ax R) μ L r P ε) : Graded.CDerOn Sg 𝓔 Ax R (.reg μ L r P ε) :=
  proof_toOn hS h

end Graded.GenReg

namespace Graded.GenLab

/-- `sub` after the block. -/
theorem sub {μ : Mode} {L : LTyRD16 T.parts Γ l} {t : CTm9BA T Γ ξ l (.lab k)} {M M' : LTyRD16 T.parts Γ k}
    (h : Graded.GenLab Sg Ax R X μ L t M) (hM : SubDD16 M M') : Graded.GenLab Sg Ax R X μ L t M' :=
  proof_sub h hM

/-- The narrowing of the stoup after the block. -/
theorem narrow {μ : Mode} {L : LTyRD16 T.parts Γ l} {t : CTm9BA T Γ ξ l (.lab k)} {M : LTyRD16 T.parts Γ k}
    (h : Graded.GenLab Sg Ax R X μ L t M) :
    ∀ {L' : LTyRD16 T.parts Γ l}, SubDD16 L' L → Graded.GenLab Sg Ax R X μ L' t M :=
  @proof_narrow 𝔸 _ _ S W _ I Γ ξ T 𝓔 Sg Ax R X l k μ L t M h

/-- forget-↓ after the block. -/
theorem toMode {μ : Mode} {L : LTyRD16 T.parts Γ l} {t : CTm9BA T Γ ξ l (.lab k)} {M : LTyRD16 T.parts Γ k}
    (h : Graded.GenLab Sg Ax R X μ L t M) :
    ∀ {μ' : Mode}, Mode.Below μ' μ → Graded.GenLab Sg Ax R X μ' L t M :=
  @proof_toMode 𝔸 _ _ S W _ I Γ ξ T 𝓔 Sg Ax R X l k μ L t M h

/-- More rules and more premises. -/
theorem mono {R' : Bool → CRuleD16 → Prop} {Y : Graded.CJudg T 𝓔 → Prop} (hR : ∀ b c, R b c → R' b c)
    (hX : ∀ j, X j → Y j) {μ : Mode} {L : LTyRD16 T.parts Γ l} {t : CTm9BA T Γ ξ l (.lab k)}
    {M : LTyRD16 T.parts Γ k} (h : Graded.GenLab Sg Ax R X μ L t M) : Graded.GenLab Sg Ax R' Y μ L t M :=
  proof_mono hR hX h

/-- The converse of generation: the block is derivable. -/
theorem toOn (hS : ∀ c, c.isGen = true → R false c) {μ : Mode} {L : LTyRD16 T.parts Γ l}
    {t : CTm9BA T Γ ξ l (.lab k)} {M : LTyRD16 T.parts Γ k}
    (h : Graded.GenLab Sg Ax R (Graded.CDerOn Sg 𝓔 Ax R) μ L t M) : Graded.CDerOn Sg 𝓔 Ax R (.lab μ L t M) :=
  proof_toOn hS h

end Graded.GenLab

theorem Graded.CJudg.Gen.mono {R' : Bool → CRuleD16 → Prop} {Y : Graded.CJudg T 𝓔 → Prop}
    (hR : ∀ b c, R b c → R' b c)
    (hX : ∀ j, X j → Y j) {j : Graded.CJudg T 𝓔} (h : j.Gen Sg Ax R X) : j.Gen Sg Ax R' Y :=
  Graded.CJudg.Gen.proof_mono hR hX h

theorem Graded.CJudg.Gen.toOn (hS : ∀ c, c.isGen = true → R false c) {j : Graded.CJudg T 𝓔}
    (h : j.Gen Sg Ax R (Graded.CDerOn Sg 𝓔 Ax R)) : Graded.CDerOn Sg 𝓔 Ax R j :=
  Graded.CJudg.Gen.proof_toOn hS h

end Closure

variable {R : Bool → CRuleD16 → Prop}

/-- Generation, for a set of rules without `frame`, `then`, `ro-inv` and `eq-effect`: by induction
on the derivation.  The rule of a former is a leaf; a structural rule is added to the block. -/
theorem Graded.CDerOn.gen_of_noFrame
    (hR : ∀ c, R false c → c ≠ .frameReg ∧ c ≠ .frameLab ∧ c ≠ .thenReg ∧ c ≠ .thenLab ∧
      c ≠ .roInv ∧ c ≠ .eqEffectReg ∧ c ≠ .eqEffectLab)
    {j : Graded.CJudg T 𝓔} (h : Graded.CDerOn Sg 𝓔 Ax R j) : j.Gen Sg Ax R (Graded.CDerOn Sg 𝓔 Ax R) :=
  Graded.CDerOn.proof_gen_of_noFrame hR h

/-- **(S6) Generation.**  With a set of rules that has the structural rules of the block and
neither `ro-inv` nor `eq-effect`, a derivable typing is the conclusion of the block of structural
rules after instances of the rule of its former, whose premises are derivable.  By (S5) and (S13)
the rules `frame` and `then` are first taken out of the derivation; a typing without `eq-effect`
has no equation in its derivation, so nothing is asked of the laws. -/
theorem Graded.CDerOn.gen (hS : ∀ c, c.isGen = true → R false c) (hI : ¬ R false .roInv)
    (hE : ¬ R false .eqEffectReg)
    (hE' : ¬ R false .eqEffectLab) {j : Graded.CJudg T 𝓔} (h : Graded.CDerOn Sg 𝓔 Ax R j) (hj : j.IsTy) :
    j.Gen Sg Ax R (Graded.CDerOn Sg 𝓔 Ax R) :=
  Graded.CDerOn.proof_gen hS hI hE hE' h hj

/-- **(S6)**, for a region. -/
theorem Graded.CDerOn.gen_reg (hS : ∀ c, c.isGen = true → R false c) (hI : ¬ R false .roInv)
    (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab) {μ : Mode} {l : S.LTy}
    {L : LTyRD16 T.parts Γ l} {r : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ} {ε : 𝓔.E Γ}
    (h : Graded.CDerOn Sg 𝓔 Ax R (.reg μ L r P ε)) : Graded.GenReg Sg Ax R (Graded.CDerOn Sg 𝓔 Ax R) μ L r P ε :=
  h.gen hS hI hE hE' trivial

/-- **(S6)**, for a label term. -/
theorem Graded.CDerOn.gen_lab (hS : ∀ c, c.isGen = true → R false c) (hI : ¬ R false .roInv)
    (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab) {μ : Mode} {l k : S.LTy}
    {L : LTyRD16 T.parts Γ l} {t : CTm9BA T Γ ξ l (.lab k)} {M : LTyRD16 T.parts Γ k}
    (h : Graded.CDerOn Sg 𝓔 Ax R (.lab μ L t M)) : Graded.GenLab Sg Ax R (Graded.CDerOn Sg 𝓔 Ax R) μ L t M :=
  h.gen hS hI hE hE' trivial

/-- **(S6)**, both ways: with the rules `R`, the derivable typings are the conclusions of the
blocks. -/
theorem Graded.cDerOn_iff_gen (hS : ∀ c, c.isGen = true → R false c) (hI : ¬ R false .roInv)
    (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab) {j : Graded.CJudg T 𝓔} (hj : j.IsTy) :
    Graded.CDerOn Sg 𝓔 Ax R j ↔ j.Gen Sg Ax R (Graded.CDerOn Sg 𝓔 Ax R) :=
  ⟨fun h => h.gen hS hI hE hE' hj, Graded.CJudg.Gen.toOn hS⟩

end Ref

end SSA
