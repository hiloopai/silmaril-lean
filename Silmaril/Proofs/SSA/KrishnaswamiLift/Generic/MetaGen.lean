module

public import Silmaril.SSA.KrishnaswamiLift.Generic.MetaGen.Defs
public import Silmaril.SSA.KrishnaswamiPartialRo.Conc.MetaThen.Thms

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

/-- The only changed rule is structural and concludes a typing. -/
private theorem back {c : CRuleD16} {j : CJudg T 𝓔}
    (ok : c.isStr = false ∨ ¬ j.IsTy) (h : Vff77e904.Ref.CStep 𝒪 𝓔 Ax X c j) :
    CStep 𝒪 𝓔 Ax X c j := by
  cases h with
  | roInv => exact (ok.elim (fun e => Bool.noConfusion e) (fun f => f trivial)).elim
  | _ => rule_by_tag SSA.V60339516.Ref.CStep <;> assumption

theorem Proofs.GenReg.iff_previous {μ : Mode} {L : LTyR T.parts Γ l}
    {r : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ} :
    GenReg 𝒪 Ax R X μ L r P ε ↔ Vff77e904.Ref.GenReg 𝒪 Ax R X μ L r P ε := by
  constructor
  · intro h
    induction h with
    | rule c hc hn hs hμ hL hP hle => exact .rule c hc hn hs.toPrevious hμ hL hP hle
    | or _ _ hp ih ih' => exact .or ih ih' hp
    | ex _ hp ih => exact .ex ih hp
    | bot hp => exact .bot hp
  · intro h
    induction h with
    | rule c hc hn hs hμ hL hP hle => exact .rule c hc hn (back (.inl hn) hs) hμ hL hP hle
    | or _ _ hp ih ih' => exact .or ih ih' hp
    | ex _ hp ih => exact .ex ih hp
    | bot hp => exact .bot hp

theorem Proofs.GenLab.iff_previous {μ : Mode} {L : LTyR T.parts Γ l}
    {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k} :
    GenLab 𝒪 Ax R X μ L t M ↔ Vff77e904.Ref.GenLab 𝒪 Ax R X μ L t M := by
  constructor
  · intro h
    induction h with
    | rule c hc hn hs hμ hL hM => exact .rule c hc hn hs.toPrevious hμ hL hM
    | meet _ _ hm ih ih' => exact .meet ih ih' hm
    | ex _ hm ih => exact .ex ih hm
  · intro h
    induction h with
    | rule c hc hn hs hμ hL hM => exact .rule c hc hn (back (.inl hn) hs) hμ hL hM
    | meet _ _ hm ih ih' => exact .meet ih ih' hm
    | ex _ hm ih => exact .ex ih hm

theorem Proofs.CJudg.Gen.iff_previous {j : CJudg T 𝓔} :
    CJudg.Gen 𝒪 Ax R X j ↔ Vff77e904.Ref.CJudg.Gen 𝒪 Ax R X j := by
  cases j with
  | reg => exact Proofs.GenReg.iff_previous
  | lab => exact Proofs.GenLab.iff_previous
  | eqReg | eqLab =>
    exact ⟨fun ⟨c, hr, hs⟩ => ⟨c, hr, hs.toPrevious⟩,
      fun ⟨c, hr, hs⟩ => ⟨c, hr, back (.inr id) hs⟩⟩

/-- The block after a rule, for a region: forget-↓, the narrowing of the stoup, `conseq` and
`sub-effect`. -/
theorem Proofs.CDerOn.block_reg {R : Bool → CRuleD16 → Prop} (hS : ∀ c, c.isGen = true → R false c)
    {μ μ₀ : Mode}
    {l : S.LTy} {L L₀ : LTyR T.parts Γ l} {r : CTm T Γ ξ l .reg} {P P₀ : CAssn T Γ} {ε ε₀ : 𝓔.E Γ}
    (h : CDerOn 𝒪 𝓔 Ax R (.reg μ₀ L₀ r P₀ ε₀)) (hμ : Mode.Below μ μ₀) (hL : SubD L L₀)
    (hP : P.Entails P₀) (hle : 𝓔.le P ε₀ ε) : CDerOn 𝒪 𝓔 Ax R (.reg μ L r P ε) :=
  .subEffectReg (hS _ rfl) _ (.conseq (hS _ rfl) _
    (.narrowReg (hS _ rfl) _ (h.toMode_reg (hS _ rfl) hμ) hL) hP) hle

/-- The block after a rule, for a label term: forget-↓, the narrowing of the stoup and `sub`. -/
theorem Proofs.CDerOn.block_lab {R : Bool → CRuleD16 → Prop} (hS : ∀ c, c.isGen = true → R false c)
    {μ μ₀ : Mode}
    {l k : S.LTy} {L L₀ : LTyR T.parts Γ l} {t : CTm T Γ ξ l (.lab k)} {M M₀ : LTyR T.parts Γ k}
    (h : CDerOn 𝒪 𝓔 Ax R (.lab μ₀ L₀ t M₀)) (hμ : Mode.Below μ μ₀) (hL : SubD L L₀)
    (hM : SubD M₀ M) : CDerOn 𝒪 𝓔 Ax R (.lab μ L t M) :=
  .subLab (hS _ rfl) _ (.narrowLab (hS _ rfl) _ (h.toMode_lab (hS _ rfl) hμ) hL) hM

/-- `⊥`, then `sub-effect` and `conseq`: a region has every type that entails `⊥`. -/
theorem Proofs.CDerOn.of_bot {R : Bool → CRuleD16 → Prop} (hS : ∀ c, c.isGen = true → R false c) {μ : Mode}
    {l : S.LTy} {L : LTyR T.parts Γ l} {r : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (hP : P.Entails .bot) : CDerOn 𝒪 𝓔 Ax R (.reg μ L r P ε) :=
  .conseq (hS _ rfl) _ (.subEffectReg (hS _ rfl) _ (.bot (hS _ rfl) _) (𝓔.one_le _ _)) hP

theorem Proofs.GenReg.toOn (hS : ∀ c, c.isGen = true → R false c) {μ : Mode} {L : LTyR T.parts Γ l}
    {r : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : GenReg 𝒪 Ax R (CDerOn 𝒪 𝓔 Ax R) μ L r P ε) : CDerOn 𝒪 𝓔 Ax R (.reg μ L r P ε) := by
  induction h with
  | rule c hc _ hs hμ hL hP hle => exact Proofs.CDerOn.block_reg hS (hs.toOn hc) hμ hL hP hle
  | or _ _ hP ih₁ ih₂ => exact .conseq (hS _ rfl) _ (.or (hS _ rfl) _ ih₁ ih₂) hP
  | ex _ hP ih => exact .conseq (hS _ rfl) _ (.exReg (hS _ rfl) _ ih) hP
  | bot hP => exact Proofs.CDerOn.of_bot hS hP

theorem Proofs.GenLab.toOn (hS : ∀ c, c.isGen = true → R false c) {μ : Mode} {L : LTyR T.parts Γ l}
    {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}
    (h : GenLab 𝒪 Ax R (CDerOn 𝒪 𝓔 Ax R) μ L t M) : CDerOn 𝒪 𝓔 Ax R (.lab μ L t M) := by
  induction h with
  | rule c hc _ hs hμ hL hM => exact Proofs.CDerOn.block_lab hS (hs.toOn hc) hμ hL hM
  | meet _ _ hM ih₁ ih₂ => exact .subLab (hS _ rfl) _ (.meet (hS _ rfl) _ ih₁ ih₂) hM
  | ex _ hM ih => exact .subLab (hS _ rfl) _ (.exLab (hS _ rfl) _ ih) hM

theorem Proofs.CJudg.Gen.toOn (hS : ∀ c, c.isGen = true → R false c) {j : CJudg T 𝓔}
    (h : CJudg.Gen 𝒪 Ax R (CDerOn 𝒪 𝓔 Ax R) j) : CDerOn 𝒪 𝓔 Ax R j := by
  cases j with
  | reg μ L r P ε => exact Proofs.GenReg.toOn hS h
  | lab μ L t M => exact Proofs.GenLab.toOn hS h
  | eqReg b L r r' P => exact let ⟨_, hc, hs⟩ := h; hs.toOn hc
  | eqLab b L t t' M => exact let ⟨_, hc, hs⟩ := h; hs.toOn hc

end SSA.V2cf150ea.Ref
