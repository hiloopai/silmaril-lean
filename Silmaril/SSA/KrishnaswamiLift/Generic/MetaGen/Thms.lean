module

public import Silmaril.SSA.KrishnaswamiLift.Generic.MetaGen.Defs
public import Silmaril.SSA.KrishnaswamiPartialRo.Conc.MetaThen.Thms
import Silmaril.Proofs.SSA.KrishnaswamiLift.Generic.MetaGen

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaGen.lean
   Revision 2cf150eaba886f3be0bd3ebb420418dd3dac3aef. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.V2cf150ea.Ref

open Designated Designated.Ref Nom SepAlg
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Specified.Ref (OpSpecs)
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {Γ : Ctx S} {ξ : Comp Γ}
variable {T : ThrModel I 𝒩} {𝓔 : CEffAlg T} {𝒪 : OpSpecs T} {Ax : CAx T}

variable {R : Bool → CRuleD16 → Prop} {X : CJudg T 𝓔 → Prop} {l k : S.LTy}

/-- Silmaril equivalence at the same rule set and premise predicate. -/
theorem GenReg.iff_previous {μ : Mode} {L : LTyR T.parts Γ l}
    {r : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ} :
    GenReg 𝒪 Ax R X μ L r P ε ↔ Vff77e904.Ref.GenReg 𝒪 Ax R X μ L r P ε :=
  Proofs.GenReg.iff_previous

/-- Silmaril equivalence at the same rule set and premise predicate. -/
theorem GenLab.iff_previous {μ : Mode} {L : LTyR T.parts Γ l}
    {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k} :
    GenLab 𝒪 Ax R X μ L t M ↔ Vff77e904.Ref.GenLab 𝒪 Ax R X μ L t M :=
  Proofs.GenLab.iff_previous

/-- Equations also agree because no read-only rule concludes an equation. -/
theorem CJudg.Gen.iff_previous {j : CJudg T 𝓔} :
    CJudg.Gen 𝒪 Ax R X j ↔ Vff77e904.Ref.CJudg.Gen 𝒪 Ax R X j :=
  Proofs.CJudg.Gen.iff_previous

/-- The block after a rule, for a region: forget-↓, the narrowing of the stoup, `conseq` and
`sub-effect`. -/
theorem CDerOn.block_reg {R : Bool → CRuleD16 → Prop} (hS : ∀ c, c.isGen = true → R false c)
    {μ μ₀ : Mode}
    {l : S.LTy} {L L₀ : LTyR T.parts Γ l} {r : CTm T Γ ξ l .reg} {P P₀ : CAssn T Γ} {ε ε₀ : 𝓔.E Γ}
    (h : CDerOn 𝒪 𝓔 Ax R (.reg μ₀ L₀ r P₀ ε₀)) (hμ : Mode.Below μ μ₀) (hL : SubD L L₀)
    (hP : P.Entails P₀) (hle : 𝓔.le P ε₀ ε) : CDerOn 𝒪 𝓔 Ax R (.reg μ L r P ε) :=
  Proofs.CDerOn.block_reg hS h hμ hL hP hle

/-- The block after a rule, for a label term: forget-↓, the narrowing of the stoup and `sub`. -/
theorem CDerOn.block_lab {R : Bool → CRuleD16 → Prop} (hS : ∀ c, c.isGen = true → R false c)
    {μ μ₀ : Mode}
    {l k : S.LTy} {L L₀ : LTyR T.parts Γ l} {t : CTm T Γ ξ l (.lab k)} {M M₀ : LTyR T.parts Γ k}
    (h : CDerOn 𝒪 𝓔 Ax R (.lab μ₀ L₀ t M₀)) (hμ : Mode.Below μ μ₀) (hL : SubD L L₀)
    (hM : SubD M₀ M) : CDerOn 𝒪 𝓔 Ax R (.lab μ L t M) :=
  Proofs.CDerOn.block_lab hS h hμ hL hM

/-- `⊥`, then `sub-effect` and `conseq`: a region has every type that entails `⊥`. -/
theorem CDerOn.of_bot {R : Bool → CRuleD16 → Prop} (hS : ∀ c, c.isGen = true → R false c) {μ : Mode}
    {l : S.LTy} {L : LTyR T.parts Γ l} {r : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (hP : P.Entails .bot) : CDerOn 𝒪 𝓔 Ax R (.reg μ L r P ε) :=
  Proofs.CDerOn.of_bot hS hP

/-- `conseq` and `sub-effect` after the block.  The inequation is at the stronger assertion; it
goes to the leaves. -/
theorem GenReg.subEffect {μ : Mode} {L : LTyR T.parts Γ l} {r : CTm T Γ ξ l .reg} {P : CAssn T Γ}
    {ε : 𝓔.E Γ} (h : GenReg 𝒪 Ax R X μ L r P ε) :
    ∀ {P' : CAssn T Γ} {ε' : 𝓔.E Γ}, P'.Entails P → 𝓔.le P' ε ε' → GenReg 𝒪 Ax R X μ L r P' ε' :=
  fun hP hle => GenReg.iff_previous.mpr
    (Vff77e904.Ref.GenReg.subEffect (GenReg.iff_previous.mp h) hP hle)

/-- `conseq` after the block. -/
theorem GenReg.conseq {μ : Mode} {L : LTyR T.parts Γ l} {r : CTm T Γ ξ l .reg} {P P' : CAssn T Γ}
    {ε : 𝓔.E Γ} (h : GenReg 𝒪 Ax R X μ L r P ε) (hP : P'.Entails P) : GenReg 𝒪 Ax R X μ L r P' ε :=
  GenReg.iff_previous.mpr
    (Vff77e904.Ref.GenReg.conseq (GenReg.iff_previous.mp h) hP)

/-- The narrowing of the stoup after the block. -/
theorem GenReg.narrow {μ : Mode} {L : LTyR T.parts Γ l} {r : CTm T Γ ξ l .reg} {P : CAssn T Γ}
    {ε : 𝓔.E Γ} (h : GenReg 𝒪 Ax R X μ L r P ε) :
    ∀ {L' : LTyR T.parts Γ l}, SubD L' L → GenReg 𝒪 Ax R X μ L' r P ε :=
  fun hL => GenReg.iff_previous.mpr
    (Vff77e904.Ref.GenReg.narrow (GenReg.iff_previous.mp h) hL)

/-- forget-↓ after the block. -/
theorem GenReg.toMode {μ : Mode} {L : LTyR T.parts Γ l} {r : CTm T Γ ξ l .reg} {P : CAssn T Γ}
    {ε : 𝓔.E Γ} (h : GenReg 𝒪 Ax R X μ L r P ε) :
    ∀ {μ' : Mode}, Mode.Below μ' μ → GenReg 𝒪 Ax R X μ' L r P ε :=
  fun hμ => GenReg.iff_previous.mpr
    (Vff77e904.Ref.GenReg.toMode (GenReg.iff_previous.mp h) hμ)

/-- More rules and more premises. -/
theorem GenReg.mono {R' : Bool → CRuleD16 → Prop} {Y : CJudg T 𝓔 → Prop} (hR : ∀ b c, R b c → R' b c)
    (hX : ∀ j, X j → Y j) {μ : Mode} {L : LTyR T.parts Γ l} {r : CTm T Γ ξ l .reg} {P : CAssn T Γ}
    {ε : 𝓔.E Γ} (h : GenReg 𝒪 Ax R X μ L r P ε) : GenReg 𝒪 Ax R' Y μ L r P ε :=
  GenReg.iff_previous.mpr
    (Vff77e904.Ref.GenReg.mono hR hX (GenReg.iff_previous.mp h))

/-- The converse of generation: the block is derivable. -/
theorem GenReg.toOn (hS : ∀ c, c.isGen = true → R false c) {μ : Mode} {L : LTyR T.parts Γ l}
    {r : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : GenReg 𝒪 Ax R (CDerOn 𝒪 𝓔 Ax R) μ L r P ε) : CDerOn 𝒪 𝓔 Ax R (.reg μ L r P ε) :=
  Proofs.GenReg.toOn hS h

/-- `sub` after the block. -/
theorem GenLab.sub {μ : Mode} {L : LTyR T.parts Γ l} {t : CTm T Γ ξ l (.lab k)} {M M' : LTyR T.parts Γ k}
    (h : GenLab 𝒪 Ax R X μ L t M) (hM : SubD M M') : GenLab 𝒪 Ax R X μ L t M' :=
  GenLab.iff_previous.mpr
    (Vff77e904.Ref.GenLab.sub (GenLab.iff_previous.mp h) hM)

/-- The narrowing of the stoup after the block. -/
theorem GenLab.narrow {μ : Mode} {L : LTyR T.parts Γ l} {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}
    (h : GenLab 𝒪 Ax R X μ L t M) :
    ∀ {L' : LTyR T.parts Γ l}, SubD L' L → GenLab 𝒪 Ax R X μ L' t M :=
  fun hL => GenLab.iff_previous.mpr
    (Vff77e904.Ref.GenLab.narrow (GenLab.iff_previous.mp h) hL)

/-- forget-↓ after the block. -/
theorem GenLab.toMode {μ : Mode} {L : LTyR T.parts Γ l} {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}
    (h : GenLab 𝒪 Ax R X μ L t M) :
    ∀ {μ' : Mode}, Mode.Below μ' μ → GenLab 𝒪 Ax R X μ' L t M :=
  fun hμ => GenLab.iff_previous.mpr
    (Vff77e904.Ref.GenLab.toMode (GenLab.iff_previous.mp h) hμ)

/-- More rules and more premises. -/
theorem GenLab.mono {R' : Bool → CRuleD16 → Prop} {Y : CJudg T 𝓔 → Prop} (hR : ∀ b c, R b c → R' b c)
    (hX : ∀ j, X j → Y j) {μ : Mode} {L : LTyR T.parts Γ l} {t : CTm T Γ ξ l (.lab k)}
    {M : LTyR T.parts Γ k} (h : GenLab 𝒪 Ax R X μ L t M) : GenLab 𝒪 Ax R' Y μ L t M :=
  GenLab.iff_previous.mpr
    (Vff77e904.Ref.GenLab.mono hR hX (GenLab.iff_previous.mp h))

/-- The converse of generation: the block is derivable. -/
theorem GenLab.toOn (hS : ∀ c, c.isGen = true → R false c) {μ : Mode} {L : LTyR T.parts Γ l}
    {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}
    (h : GenLab 𝒪 Ax R (CDerOn 𝒪 𝓔 Ax R) μ L t M) : CDerOn 𝒪 𝓔 Ax R (.lab μ L t M) :=
  Proofs.GenLab.toOn hS h

theorem CJudg.Gen.mono {R' : Bool → CRuleD16 → Prop} {Y : CJudg T 𝓔 → Prop}
    (hR : ∀ b c, R b c → R' b c)
    (hX : ∀ j, X j → Y j) {j : CJudg T 𝓔} (h : CJudg.Gen 𝒪 Ax R X j) : CJudg.Gen 𝒪 Ax R' Y j :=
  CJudg.Gen.iff_previous.mpr
    (Vff77e904.Ref.CJudg.Gen.mono hR hX (CJudg.Gen.iff_previous.mp h))

theorem CJudg.Gen.toOn (hS : ∀ c, c.isGen = true → R false c) {j : CJudg T 𝓔}
    (h : CJudg.Gen 𝒪 Ax R (CDerOn 𝒪 𝓔 Ax R) j) : CDerOn 𝒪 𝓔 Ax R j :=
  Proofs.CJudg.Gen.toOn hS h

/-- Generation, for a set of rules without `frame`, `then`, `ro-inv` and `eq-effect`: by induction
on the derivation.  The rule of a former is a leaf; a structural rule is added to the block. -/
theorem CDerOn.gen_of_noFrame
    (hR : ∀ c, R false c → c ≠ .frameReg ∧ c ≠ .frameLab ∧ c ≠ .thenReg ∧ c ≠ .thenLab ∧
      c ≠ .roInv ∧ c ≠ .eqEffectReg ∧ c ≠ .eqEffectLab)
    {j : CJudg T 𝓔} (h : CDerOn 𝒪 𝓔 Ax R j) : CJudg.Gen 𝒪 Ax R (CDerOn 𝒪 𝓔 Ax R) j :=
  CJudg.Gen.iff_previous.mpr <| (Vff77e904.Ref.CDerOn.gen_of_noFrame hR h.toPrevious).mono
    (fun _ _ => id) (fun _ => V60339516.Ref.CDerOn.ofPrevious (fun hc => (hR _ hc).2.2.2.2.1 rfl))

/-- **(S6) Generation.**  With a set of rules that has the structural rules of the block and
neither `ro-inv` nor `eq-effect`, a derivable typing is the conclusion of the block of structural
rules after instances of the rule of its former, whose premises are derivable.  By (S5) and (S13)
the rules `frame` and `then` are first taken out of the derivation; a typing without `eq-effect`
has no equation in its derivation, so nothing is asked of the laws. -/
theorem CDerOn.gen (hS : ∀ c, c.isGen = true → R false c) (hI : ¬ R false .roInv)
    (hE : ¬ R false .eqEffectReg)
    (hE' : ¬ R false .eqEffectLab) {j : CJudg T 𝓔} (h : CDerOn 𝒪 𝓔 Ax R j) (hj : j.IsTy) :
    CJudg.Gen 𝒪 Ax R (CDerOn 𝒪 𝓔 Ax R) j :=
  CJudg.Gen.iff_previous.mpr <| (Vff77e904.Ref.CDerOn.gen hS hI hE hE' h.toPrevious hj).mono
    (fun _ _ => id) (fun _ => V60339516.Ref.CDerOn.ofPrevious hI)

/-- **(S6)**, for a region. -/
theorem CDerOn.gen_reg (hS : ∀ c, c.isGen = true → R false c) (hI : ¬ R false .roInv)
    (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab) {μ : Mode} {l : S.LTy}
    {L : LTyR T.parts Γ l} {r : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : CDerOn 𝒪 𝓔 Ax R (.reg μ L r P ε)) : GenReg 𝒪 Ax R (CDerOn 𝒪 𝓔 Ax R) μ L r P ε :=
  CDerOn.gen hS hI hE hE' h trivial

/-- **(S6)**, for a label term. -/
theorem CDerOn.gen_lab (hS : ∀ c, c.isGen = true → R false c) (hI : ¬ R false .roInv)
    (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab) {μ : Mode} {l k : S.LTy}
    {L : LTyR T.parts Γ l} {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}
    (h : CDerOn 𝒪 𝓔 Ax R (.lab μ L t M)) : GenLab 𝒪 Ax R (CDerOn 𝒪 𝓔 Ax R) μ L t M :=
  CDerOn.gen hS hI hE hE' h trivial

/-- **(S6)**, both ways: with the rules `R`, the derivable typings are the conclusions of the
blocks. -/
theorem cDerOn_iff_gen (hS : ∀ c, c.isGen = true → R false c) (hI : ¬ R false .roInv)
    (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab) {j : CJudg T 𝓔} (hj : j.IsTy) :
    CDerOn 𝒪 𝓔 Ax R j ↔ CJudg.Gen 𝒪 Ax R (CDerOn 𝒪 𝓔 Ax R) j :=
  ⟨fun h => CDerOn.gen hS hI hE hE' h hj, CJudg.Gen.toOn hS⟩

end SSA.V2cf150ea.Ref

namespace SSA.V60339516.Ref.CDerOn
export SSA.V2cf150ea.Ref.CDerOn (block_lab block_reg gen gen_lab gen_of_noFrame gen_reg of_bot)
end SSA.V60339516.Ref.CDerOn
