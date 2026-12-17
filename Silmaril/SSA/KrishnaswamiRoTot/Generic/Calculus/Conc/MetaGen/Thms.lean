module

public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.MetaGen.Defs
import Silmaril.Proofs.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.MetaGen

/-!
Neel Krishnaswami, *ssa-v2*, `lean/SSA/Generic/Calculus/Conc/MetaGen.lean`
at `029ee33c7f2a022ced9aab709519aa7b191b8c63`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.V029ee33c

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {Γ : Ctx S} {ξ : Comp Γ}

variable {T : ThrModel I 𝒩} {𝓔 : CEffAlg T} {𝒪 : Specified.Ref.OpSpecs T} {Ax : CAx T}

theorem CDerOn.block_reg {R : Bool → CRule → Prop} (hS : ∀ c, c.isGen = true → R false c)
    {μ μ₀ : Mode}
    {l : S.LTy} {L L₀ : LTyR T.parts Γ l} {r : CTm T Γ ξ l .reg} {P P₀ : CAssn T Γ} {ε ε₀ : 𝓔.E Γ}
    (h : CDerOn 𝒪 𝓔 Ax R (.reg μ₀ L₀ r P₀ ε₀)) (hμ : Mode.Below μ μ₀) (hL : SubD L L₀)
    (hP : P.Entails P₀) (hle : 𝓔.le P ε₀ ε) : CDerOn 𝒪 𝓔 Ax R (.reg μ L r P ε) :=
  CDerOn.proof_block_reg hS h hμ hL hP hle

theorem CDerOn.block_lab {R : Bool → CRule → Prop} (hS : ∀ c, c.isGen = true → R false c)
    {μ μ₀ : Mode}
    {l k : S.LTy} {L L₀ : LTyR T.parts Γ l} {t : CTm T Γ ξ l (.lab k)} {M M₀ : LTyR T.parts Γ k}
    (h : CDerOn 𝒪 𝓔 Ax R (.lab μ₀ L₀ t M₀)) (hμ : Mode.Below μ μ₀) (hL : SubD L L₀)
    (hM : SubD M₀ M) : CDerOn 𝒪 𝓔 Ax R (.lab μ L t M) :=
  CDerOn.proof_block_lab hS h hμ hL hM

theorem CDerOn.of_bot {R : Bool → CRule → Prop} (hS : ∀ c, c.isGen = true → R false c) {μ : Mode}
    {l : S.LTy} {L : LTyR T.parts Γ l} {r : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (hP : P.Entails .bot) : CDerOn 𝒪 𝓔 Ax R (.reg μ L r P ε) :=
  CDerOn.proof_of_bot hS hP

section Closure

variable {R : Bool → CRule → Prop} {X : CJudg T 𝓔 → Prop} {l k : S.LTy}

namespace GenReg

theorem subEffect {μ : Mode} {L : LTyR T.parts Γ l} {r : CTm T Γ ξ l .reg} {P : CAssn T Γ}
    {ε : 𝓔.E Γ} (h : GenReg 𝒪 Ax R X μ L r P ε) :
    ∀ {P' : CAssn T Γ} {ε' : 𝓔.E Γ}, P'.Entails P → 𝓔.le P' ε ε' → GenReg 𝒪 Ax R X μ L r P' ε' :=
  proof_subEffect h

theorem conseq {μ : Mode} {L : LTyR T.parts Γ l} {r : CTm T Γ ξ l .reg} {P P' : CAssn T Γ}
    {ε : 𝓔.E Γ} (h : GenReg 𝒪 Ax R X μ L r P ε) (hP : P'.Entails P) : GenReg 𝒪 Ax R X μ L r P' ε :=
  proof_conseq h hP

theorem narrow {μ : Mode} {L : LTyR T.parts Γ l} {r : CTm T Γ ξ l .reg} {P : CAssn T Γ}
    {ε : 𝓔.E Γ} (h : GenReg 𝒪 Ax R X μ L r P ε) :
    ∀ {L' : LTyR T.parts Γ l}, SubD L' L → GenReg 𝒪 Ax R X μ L' r P ε :=
  proof_narrow h

theorem toMode {μ : Mode} {L : LTyR T.parts Γ l} {r : CTm T Γ ξ l .reg} {P : CAssn T Γ}
    {ε : 𝓔.E Γ} (h : GenReg 𝒪 Ax R X μ L r P ε) :
    ∀ {μ' : Mode}, Mode.Below μ' μ → GenReg 𝒪 Ax R X μ' L r P ε :=
  proof_toMode h

theorem mono {R' : Bool → CRule → Prop} {Y : CJudg T 𝓔 → Prop} (hR : ∀ b c, R b c → R' b c)
    (hX : ∀ j, X j → Y j) {μ : Mode} {L : LTyR T.parts Γ l} {r : CTm T Γ ξ l .reg} {P : CAssn T Γ}
    {ε : 𝓔.E Γ} (h : GenReg 𝒪 Ax R X μ L r P ε) : GenReg 𝒪 Ax R' Y μ L r P ε :=
  proof_mono hR hX h

theorem toOn (hS : ∀ c, c.isGen = true → R false c) {μ : Mode} {L : LTyR T.parts Γ l}
    {r : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : GenReg 𝒪 Ax R (CDerOn 𝒪 𝓔 Ax R) μ L r P ε) : CDerOn 𝒪 𝓔 Ax R (.reg μ L r P ε) :=
  proof_toOn hS h

end GenReg

namespace GenLab

theorem sub {μ : Mode} {L : LTyR T.parts Γ l} {t : CTm T Γ ξ l (.lab k)} {M M' : LTyR T.parts Γ k}
    (h : GenLab 𝒪 Ax R X μ L t M) (hM : SubD M M') : GenLab 𝒪 Ax R X μ L t M' :=
  proof_sub h hM

theorem narrow {μ : Mode} {L : LTyR T.parts Γ l} {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}
    (h : GenLab 𝒪 Ax R X μ L t M) :
    ∀ {L' : LTyR T.parts Γ l}, SubD L' L → GenLab 𝒪 Ax R X μ L' t M :=
  proof_narrow h

theorem toMode {μ : Mode} {L : LTyR T.parts Γ l} {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}
    (h : GenLab 𝒪 Ax R X μ L t M) :
    ∀ {μ' : Mode}, Mode.Below μ' μ → GenLab 𝒪 Ax R X μ' L t M :=
  proof_toMode h

theorem mono {R' : Bool → CRule → Prop} {Y : CJudg T 𝓔 → Prop} (hR : ∀ b c, R b c → R' b c)
    (hX : ∀ j, X j → Y j) {μ : Mode} {L : LTyR T.parts Γ l} {t : CTm T Γ ξ l (.lab k)}
    {M : LTyR T.parts Γ k} (h : GenLab 𝒪 Ax R X μ L t M) : GenLab 𝒪 Ax R' Y μ L t M :=
  proof_mono hR hX h

theorem toOn (hS : ∀ c, c.isGen = true → R false c) {μ : Mode} {L : LTyR T.parts Γ l}
    {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}
    (h : GenLab 𝒪 Ax R (CDerOn 𝒪 𝓔 Ax R) μ L t M) : CDerOn 𝒪 𝓔 Ax R (.lab μ L t M) :=
  proof_toOn hS h

end GenLab

theorem CJudg.Gen.mono {R' : Bool → CRule → Prop} {Y : CJudg T 𝓔 → Prop}
    (hR : ∀ b c, R b c → R' b c)
    (hX : ∀ j, X j → Y j) {j : CJudg T 𝓔} (h : CJudg.Gen 𝒪 Ax R X j) : CJudg.Gen 𝒪 Ax R' Y j :=
  CJudg.Gen.proof_mono hR hX h

theorem CJudg.Gen.toOn (hS : ∀ c, c.isGen = true → R false c) {j : CJudg T 𝓔}
    (h : CJudg.Gen 𝒪 Ax R (CDerOn 𝒪 𝓔 Ax R) j) : CDerOn 𝒪 𝓔 Ax R j :=
  CJudg.Gen.proof_toOn hS h

end Closure

variable {R : Bool → CRule → Prop}

theorem CDerOn.gen_of_noFrame
    (hR : ∀ c, R false c → c ≠ .frameReg ∧ c ≠ .frameLab ∧ c ≠ .thenReg ∧ c ≠ .thenLab ∧
      c ≠ .roInv ∧ c ≠ .roInvTot)
    (hE : ∀ b, ¬ R b .eqEffectReg) (hE' : ∀ b, ¬ R b .eqEffectLab)
    {j : CJudg T 𝓔} (h : CDerOn 𝒪 𝓔 Ax R j) : CJudg.Gen 𝒪 Ax R (CDerOn 𝒪 𝓔 Ax R) j :=
  CDerOn.proof_gen_of_noFrame hR hE hE' h

/-- Generate a typing from structural rules when both transfers and both read-only rules are excluded. -/
theorem CDerOn.gen (hS : ∀ c, c.isGen = true → R false c) (hI : CRule.NoRo R)
    (hE : ∀ b, ¬ R b .eqEffectReg)
    (hE' : ∀ b, ¬ R b .eqEffectLab) {j : CJudg T 𝓔} (h : CDerOn 𝒪 𝓔 Ax R j) (hj : j.IsTy) :
    CJudg.Gen 𝒪 Ax R (CDerOn 𝒪 𝓔 Ax R) j :=
  CDerOn.proof_gen hS hI hE hE' h hj

theorem CDerOn.gen_reg (hS : ∀ c, c.isGen = true → R false c) (hI : CRule.NoRo R)
    (hE : ∀ b, ¬ R b .eqEffectReg) (hE' : ∀ b, ¬ R b .eqEffectLab) {μ : Mode} {l : S.LTy}
    {L : LTyR T.parts Γ l} {r : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : CDerOn 𝒪 𝓔 Ax R (.reg μ L r P ε)) : GenReg 𝒪 Ax R (CDerOn 𝒪 𝓔 Ax R) μ L r P ε :=
  h.gen hS hI hE hE' trivial

theorem CDerOn.gen_lab (hS : ∀ c, c.isGen = true → R false c) (hI : CRule.NoRo R)
    (hE : ∀ b, ¬ R b .eqEffectReg) (hE' : ∀ b, ¬ R b .eqEffectLab) {μ : Mode} {l k : S.LTy}
    {L : LTyR T.parts Γ l} {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}
    (h : CDerOn 𝒪 𝓔 Ax R (.lab μ L t M)) : GenLab 𝒪 Ax R (CDerOn 𝒪 𝓔 Ax R) μ L t M :=
  h.gen hS hI hE hE' trivial

theorem CRule.noRoInv_of_isGen (c : CRule) (h : c.isGen = true) : CRule.NoRoInv c := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (rintro rfl; exact absurd h (by decide))

/-- The set of rules `CRule.NoRoInv` has neither `ro-inv` nor `ro-inv↓`. -/
theorem CRule.noRo_noRoInv : CRule.NoRo fun _ => CRule.NoRoInv :=
  ⟨fun h => h.1 rfl, fun h => h.2.1 rfl⟩

theorem CRule.not_noRoInv : ¬ CRule.NoRoInv .roInv := fun h => h.1 rfl

/-- The rules but `ro-inv` and `eq-effect` have the rules of the partial mode beside those of the
total mode. -/
theorem CRule.hasPart_noRoInv : CRule.HasPart fun _ => CRule.NoRoInv :=
  ⟨fun _ => ⟨by decide, by decide, by decide, by decide⟩,
    fun _ => ⟨by decide, by decide, by decide, by decide⟩,
    fun _ => ⟨by decide, by decide, by decide, by decide⟩⟩

theorem cDerOn_iff_gen (hS : ∀ c, c.isGen = true → R false c) (hI : CRule.NoRo R)
    (hE : ∀ b, ¬ R b .eqEffectReg) (hE' : ∀ b, ¬ R b .eqEffectLab) {j : CJudg T 𝓔} (hj : j.IsTy) :
    CDerOn 𝒪 𝓔 Ax R j ↔ CJudg.Gen 𝒪 Ax R (CDerOn 𝒪 𝓔 Ax R) j :=
  ⟨fun h => h.gen hS hI hE hE' hj, CJudg.Gen.toOn hS⟩

end Ref

end SSA.V029ee33c
