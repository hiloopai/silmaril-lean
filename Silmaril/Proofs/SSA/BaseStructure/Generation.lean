module

public import Silmaril.SSA.BaseStructure.Defs
import Silmaril.Proofs.SSA.BaseStructure.Rules
import Silmaril.Proofs.SSA.BaseStructure.Then
import Silmaril.Proofs.SSA.BaseStructure.Frame

/-!
# Generation by a finite tree of structural rules

Extends Neel Krishnaswami's *ssa-v2*, §§1 and 6.6 of `notes/lab-assertions-theory.md`.
See `NOTICES/KrishnaswamiSSA` and `docs/projects/compilers/ssa-base-structure.md`.
-/

public section

namespace SSA.BaseStructure.Proofs

open Nom SepAlg Ref
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {𝓔 : EffAlg I} {Sg : Specs I} {Γ : Ctx S}

theorem heap_order (N : Type) [DecidableEq N] [Infinite N] :
    OrderLaws (HeapTypicality.effects N) :=
  ⟨fun _ a => Fx.le_refl a, fun h k => Fx.le.trans h k, fun h _ => h, fun _ a => Fx.one_le a⟩

theorem step_mono {X Y : Judg I 𝓔 → Prop} (hX : ∀ j, X j → Y j) {c : Rule} {j : Judg I 𝓔}
    (h : Step Sg 𝓔 X c j) : Step Sg 𝓔 Y c j := by
  cases h <;> rule_by_tag SSA.BaseStructure.Step <;> first | assumption | exact hX _ ‹_›

theorem induction_step {R : Rule → Prop} {motive : Judg I 𝓔 → Prop}
    (hstep : ∀ c j, R c → Step Sg 𝓔 (fun j => On Sg 𝓔 R j ∧ motive j) c j → motive j)
    {j : Judg I 𝓔} (h : On Sg 𝓔 R j) : motive j := by
  induction h <;> (refine hstep _ _ ‹R _› ?_
                   rule_by_tag SSA.BaseStructure.Step <;> first | assumption | exact ⟨‹_›, ‹_›⟩)

theorem le_wk (g : EffectSubst 𝓔) {A : S.Ty} {P : Assn I Γ} {ε ε' : 𝓔.E Γ}
    (h : 𝓔.le P ε ε') : 𝓔.le (P.wk (A := A)) (𝓔.wk ε) (𝓔.wk ε') := by
  rw [Assn.wk_eq_ren, ← Assn.substS_ofRen, ← g.of_wk, ← g.of_wk]
  exact g.le_subst _ h
/-- forget-↓, to a mode below, for the derivations with a set of rules. -/
theorem onMode_reg {R : Rule → Prop} (hf : R .forgetReg) {μ μ' : Mode} {l : S.LTy}
    {L : LTyR I Γ l} {r : RTm I Γ l .reg} {P : Assn I Γ} {ε : 𝓔.E Γ}
    (h : On Sg 𝓔 R (.reg μ L r P ε)) (hμ : Mode.Below μ' μ) :
    On Sg 𝓔 R (.reg μ' L r P ε) := by
  cases μ' with
  | tot => cases hμ rfl; exact h
  | part =>
    cases μ with
    | part => exact h
    | tot => exact .forgetReg hf h

theorem onMode_lab {R : Rule → Prop} (hf : R .forgetLab) {μ μ' : Mode} {l k : S.LTy}
    {L : LTyR I Γ l} {t : RTm I Γ l (.lab k)} {M : LTyR I Γ k}
    (h : On Sg 𝓔 R (.lab μ L t M)) (hμ : Mode.Below μ' μ) : On Sg 𝓔 R (.lab μ' L t M) := by
  cases μ' with
  | tot => cases hμ rfl; exact h
  | part =>
    cases μ with
    | part => exact h
    | tot => exact .forgetLab hf h

/-- The block after a rule, for a region: forget-↓, the narrowing of the stoup, `conseq` and
`sub-effect`. -/
theorem block_reg {R : Rule → Prop} (hS : ∀ c, c.isGen = true → R c) {μ μ₀ : Mode}
    {l : S.LTy} {L L₀ : LTyR I Γ l} {r : RTm I Γ l .reg} {P P₀ : Assn I Γ} {ε ε₀ : 𝓔.E Γ}
    (h : On Sg 𝓔 R (.reg μ₀ L₀ r P₀ ε₀)) (hμ : Mode.Below μ μ₀) (hL : SubD L L₀)
    (hP : P.Entails P₀) (hle : 𝓔.le P ε₀ ε) : On Sg 𝓔 R (.reg μ L r P ε) :=
  .subEffectReg (hS _ rfl) (.conseq (hS _ rfl)
    (.narrowReg (hS _ rfl) (onMode_reg (hS _ rfl) h hμ) hL) hP) hle

/-- The block after a rule, for a label term: forget-↓, the narrowing of the stoup and `sub`. -/
theorem block_lab {R : Rule → Prop} (hS : ∀ c, c.isGen = true → R c) {μ μ₀ : Mode}
    {l k : S.LTy} {L L₀ : LTyR I Γ l} {t : RTm I Γ l (.lab k)} {M M₀ : LTyR I Γ k}
    (h : On Sg 𝓔 R (.lab μ₀ L₀ t M₀)) (hμ : Mode.Below μ μ₀) (hL : SubD L L₀)
    (hM : SubD M₀ M) : On Sg 𝓔 R (.lab μ L t M) :=
  .subLab (hS _ rfl) (.narrowLab (hS _ rfl) (onMode_lab (hS _ rfl) h hμ) hL) hM

/-- `⊥`, then `sub-effect` and `conseq`: a region has every type that entails `⊥`. -/
theorem of_bot (o : OrderLaws 𝓔) {R : Rule → Prop} (hS : ∀ c, c.isGen = true → R c) {μ : Mode}
    {l : S.LTy} {L : LTyR I Γ l} {r : RTm I Γ l .reg} {P : Assn I Γ} {ε : 𝓔.E Γ}
    (hP : P.Entails .bot) : On Sg 𝓔 R (.reg μ L r P ε) :=
  .conseq (hS _ rfl) (.subEffectReg (hS _ rfl) (.bot (hS _ rfl)) (o.one_le _ _)) hP

variable {R : Rule → Prop} {X : Judg I 𝓔 → Prop} {l k : S.LTy}

/-- `conseq` and `sub-effect` after the block.  The inequation is at the stronger assertion; it
goes to the leaves. -/
theorem reg_subEffect (g : EffectSubst 𝓔) (o : OrderLaws 𝓔) {μ : Mode} {L : LTyR I Γ l} {r : RTm I Γ l .reg} {P : Assn I Γ}
    {ε : 𝓔.E Γ} (h : GenReg Sg R X μ L r P ε) :
    ∀ {P' : Assn I Γ} {ε' : 𝓔.E Γ}, P'.Entails P → 𝓔.le P' ε ε' → GenReg Sg R X μ L r P' ε' := by
  induction h with
  | rule c hR hc hs hμ hL hP hle =>
    intro P' ε' hP' h'
    exact .rule c hR hc hs hμ hL (hP'.trans hP) (o.le_trans (o.le_conseq hle hP') h')
  | @or _ _ _ _ _ _ P₁ P₂ _ _ _ hP ih₁ ih₂ =>
    intro P' ε' hP' h'
    exact .or (P₁ := P'.and P₁) (P₂ := P'.and P₂)
      (ih₁ (fun _ _ hw => hw.2) (o.le_conseq h' fun _ _ hw => hw.1))
      (ih₂ (fun _ _ hw => hw.2) (o.le_conseq h' fun _ _ hw => hw.1))
      (fun γ _ hw => (hP γ (hP' γ hw)).imp (fun h₁ => ⟨hw, h₁⟩) fun h₂ => ⟨hw, h₂⟩)
  | @ex _ _ _ _ _ _ _ P₀ _ _ hP ih =>
    intro P' ε' hP' h'
    exact .ex (P₀ := P'.wk.and P₀)
      (ih (fun _ _ hw => hw.2) (o.le_conseq (le_wk g h') fun _ _ hw => hw.1))
      (fun γ _ hw => by
        obtain ⟨a, ha⟩ := hP γ (hP' γ hw)
        exact ⟨a, hw, ha⟩)
  | bot hP =>
    intro P' ε' hP' _
    exact .bot (hP'.trans hP)

/-- `conseq` after the block. -/
theorem reg_conseq (g : EffectSubst 𝓔) (o : OrderLaws 𝓔) {μ : Mode} {L : LTyR I Γ l} {r : RTm I Γ l .reg} {P P' : Assn I Γ}
    {ε : 𝓔.E Γ} (h : GenReg Sg R X μ L r P ε) (hP : P'.Entails P) : GenReg Sg R X μ L r P' ε :=
  reg_subEffect g o h hP (o.le_refl _ _)

/-- The narrowing of the stoup after the block. -/
theorem reg_narrow {μ : Mode} {L : LTyR I Γ l} {r : RTm I Γ l .reg} {P : Assn I Γ}
    {ε : 𝓔.E Γ} (h : GenReg Sg R X μ L r P ε) :
    ∀ {L' : LTyR I Γ l}, SubD L' L → GenReg Sg R X μ L' r P ε := by
  induction h with
  | rule c hR hc hs hμ hL hP hle => intro L' hL'; exact .rule c hR hc hs hμ (hL'.trans hL) hP hle
  | or _ _ hP ih₁ ih₂ => intro L' hL'; exact .or (ih₁ hL') (ih₂ hL') hP
  | ex _ hP ih => intro L' hL'; exact .ex (ih hL'.wk) hP
  | bot hP => intro L' _; exact .bot hP

/-- forget-↓ after the block. -/
theorem reg_toMode {μ : Mode} {L : LTyR I Γ l} {r : RTm I Γ l .reg} {P : Assn I Γ}
    {ε : 𝓔.E Γ} (h : GenReg Sg R X μ L r P ε) :
    ∀ {μ' : Mode}, Mode.Below μ' μ → GenReg Sg R X μ' L r P ε := by
  induction h with
  | rule c hR hc hs hμ hL hP hle => intro μ' hμ'; exact .rule c hR hc hs (hμ'.trans hμ) hL hP hle
  | or _ _ hP ih₁ ih₂ => intro μ' hμ'; exact .or (ih₁ hμ') (ih₂ hμ') hP
  | ex _ hP ih => intro μ' hμ'; exact .ex (ih hμ') hP
  | bot hP => intro μ' _; exact .bot hP

/-- More rules and more premises. -/
theorem reg_mono {R' : Rule → Prop} {Y : Judg I 𝓔 → Prop} (hR : ∀ c, R c → R' c)
    (hX : ∀ j, X j → Y j) {μ : Mode} {L : LTyR I Γ l} {r : RTm I Γ l .reg} {P : Assn I Γ}
    {ε : 𝓔.E Γ} (h : GenReg Sg R X μ L r P ε) : GenReg Sg R' Y μ L r P ε := by
  induction h with
  | rule c hc hsyn hs hμ hL hP hle => exact .rule c (hR c hc) hsyn (step_mono hX hs) hμ hL hP hle
  | or _ _ hP ih₁ ih₂ => exact .or ih₁ ih₂ hP
  | ex _ hP ih => exact .ex ih hP
  | bot hP => exact .bot hP

/-- The converse of generation: the block is derivable. -/
theorem reg_toOn (o : OrderLaws 𝓔) (hS : ∀ c, c.isGen = true → R c) {μ : Mode} {L : LTyR I Γ l}
    {r : RTm I Γ l .reg} {P : Assn I Γ} {ε : 𝓔.E Γ}
    (h : GenReg Sg R (On Sg 𝓔 R) μ L r P ε) : On Sg 𝓔 R (.reg μ L r P ε) := by
  induction h with
  | rule c hc _ hs hμ hL hP hle => exact block_reg hS (stepOn hc hs) hμ hL hP hle
  | or _ _ hP ih₁ ih₂ => exact .conseq (hS _ rfl) (.or (hS _ rfl) ih₁ ih₂) hP
  | ex _ hP ih => exact .conseq (hS _ rfl) (.exReg (hS _ rfl) ih) hP
  | bot hP => exact of_bot o hS hP

/-- `sub` after the block. -/
theorem lab_sub {μ : Mode} {L : LTyR I Γ l} {t : RTm I Γ l (.lab k)} {M M' : LTyR I Γ k}
    (h : GenLab Sg R X μ L t M) (hM : SubD M M') : GenLab Sg R X μ L t M' := by
  cases h with
  | rule c hR hc hs hμ hL hM₀ => exact .rule c hR hc hs hμ hL (hM₀.trans hM)
  | meet h₁ h₂ hM₀ => exact .meet h₁ h₂ (hM₀.trans hM)
  | ex h hM₀ => exact .ex h (hM₀.trans hM)

/-- The narrowing of the stoup after the block. -/
theorem lab_narrow {μ : Mode} {L : LTyR I Γ l} {t : RTm I Γ l (.lab k)} {M : LTyR I Γ k}
    (h : GenLab Sg R X μ L t M) :
    ∀ {L' : LTyR I Γ l}, SubD L' L → GenLab Sg R X μ L' t M := by
  induction h with
  | rule c hR hc hs hμ hL hM => intro L' hL'; exact .rule c hR hc hs hμ (hL'.trans hL) hM
  | meet _ _ hM ih₁ ih₂ => intro L' hL'; exact .meet (ih₁ hL') (ih₂ hL') hM
  | ex _ hM ih => intro L' hL'; exact .ex (ih hL'.wk) hM

/-- forget-↓ after the block. -/
theorem lab_toMode {μ : Mode} {L : LTyR I Γ l} {t : RTm I Γ l (.lab k)} {M : LTyR I Γ k}
    (h : GenLab Sg R X μ L t M) :
    ∀ {μ' : Mode}, Mode.Below μ' μ → GenLab Sg R X μ' L t M := by
  induction h with
  | rule c hR hc hs hμ hL hM => intro μ' hμ'; exact .rule c hR hc hs (hμ'.trans hμ) hL hM
  | meet _ _ hM ih₁ ih₂ => intro μ' hμ'; exact .meet (ih₁ hμ') (ih₂ hμ') hM
  | ex _ hM ih => intro μ' hμ'; exact .ex (ih hμ') hM

/-- More rules and more premises. -/
theorem lab_mono {R' : Rule → Prop} {Y : Judg I 𝓔 → Prop} (hR : ∀ c, R c → R' c)
    (hX : ∀ j, X j → Y j) {μ : Mode} {L : LTyR I Γ l} {t : RTm I Γ l (.lab k)}
    {M : LTyR I Γ k} (h : GenLab Sg R X μ L t M) : GenLab Sg R' Y μ L t M := by
  induction h with
  | rule c hc hsyn hs hμ hL hM => exact .rule c (hR c hc) hsyn (step_mono hX hs) hμ hL hM
  | meet _ _ hM ih₁ ih₂ => exact .meet ih₁ ih₂ hM
  | ex _ hM ih => exact .ex ih hM

/-- The converse of generation: the block is derivable. -/
theorem lab_toOn (hS : ∀ c, c.isGen = true → R c) {μ : Mode} {L : LTyR I Γ l}
    {t : RTm I Γ l (.lab k)} {M : LTyR I Γ k}
    (h : GenLab Sg R (On Sg 𝓔 R) μ L t M) : On Sg 𝓔 R (.lab μ L t M) := by
  induction h with
  | rule c hc _ hs hμ hL hM => exact block_lab hS (stepOn hc hs) hμ hL hM
  | meet _ _ hM ih₁ ih₂ => exact .subLab (hS _ rfl) (.meet (hS _ rfl) ih₁ ih₂) hM
  | ex _ hM ih => exact .subLab (hS _ rfl) (.exLab (hS _ rfl) ih) hM

theorem gen_mono {R' : Rule → Prop} {Y : Judg I 𝓔 → Prop} (hR : ∀ c, R c → R' c)
    (hX : ∀ j, X j → Y j) {j : Judg I 𝓔} (h : Gen Sg R X j) : Gen Sg R' Y j := by
  cases j with
  | reg μ L r P ε => exact reg_mono hR hX h
  | lab μ L t M => exact lab_mono hR hX h
  | eqReg L r r' P => exact h.imp fun c hc => ⟨hR c hc.1, step_mono hX hc.2⟩
  | eqLab L t t' M => exact h.imp fun c hc => ⟨hR c hc.1, step_mono hX hc.2⟩

theorem gen_toOn (o : OrderLaws 𝓔) (hS : ∀ c, c.isGen = true → R c) {j : Judg I 𝓔}
    (h : Gen Sg R (On Sg 𝓔 R) j) : On Sg 𝓔 R j := by
  cases j with
  | reg μ L r P ε => exact reg_toOn o hS h
  | lab μ L t M => exact lab_toOn hS h
  | eqReg L r r' P => exact let ⟨_, hc, hs⟩ := h; stepOn hc hs
  | eqLab L t t' M => exact let ⟨_, hc, hs⟩ := h; stepOn hc hs

/-- Generation, for a set of rules without `frame`, `then`, `ro-inv` and `eq-effect`: by induction
on the derivation.  The rule of a former is a leaf; a structural rule is added to the block. -/
theorem gen_reduced (g : EffectSubst 𝓔) (o : OrderLaws 𝓔)
    (hR : ∀ c, R c → c ≠ .frameReg ∧ c ≠ .frameLab ∧ c ≠ .thenReg ∧ c ≠ .thenLab ∧ c ≠ .roInv ∧
      c ≠ .eqEffectReg ∧ c ≠ .eqEffectLab)
    {j : Judg I 𝓔} (h : On Sg 𝓔 R j) : Gen Sg R (On Sg 𝓔 R) j := by
  refine induction_step (motive := Gen Sg R (On Sg 𝓔 R)) (fun c j hc hs => ?_) h
  cases hsyn : c.isStr with
  | false =>
    cases j with
    | reg μ L r P ε =>
      exact GenReg.rule c hc hsyn (step_mono (fun _ h => h.1) hs) (Mode.Below.refl _) (SubD.refl _)
        (Assn.Entails.refl _) (o.le_refl _ _)
    | lab μ L t M =>
      exact GenLab.rule c hc hsyn (step_mono (fun _ h => h.1) hs) (Mode.Below.refl _) (SubD.refl _)
        (SubD.refl _)
    | eqReg L r r' P => exact ⟨c, hc, step_mono (fun _ h => h.1) hs⟩
    | eqLab L t t' M => exact ⟨c, hc, step_mono (fun _ h => h.1) hs⟩
  | true =>
    cases hs with
    | forgetLab h => exact lab_toMode h.2 (Mode.Below.part _)
    | subLab h hM => exact lab_sub h.2 hM
    | narrowLab h hL => exact lab_narrow h.2 hL
    | meet h h' => exact GenLab.meet h.2 h'.2 (SubD.refl _)
    | exLab h => exact GenLab.ex h.2 (SubD.refl _)
    | conseq h hP => exact reg_conseq g o h.2 hP
    | narrowReg h hL => exact reg_narrow h.2 hL
    | or h h' => exact GenReg.or h.2 h'.2 (Assn.Entails.refl _)
    | bot => exact GenReg.bot (Assn.Entails.refl _)
    | exReg h => exact GenReg.ex h.2 (Assn.Entails.refl _)
    | forgetReg h => exact reg_toMode h.2 (Mode.Below.part _)
    | subEffectReg h hle => exact reg_subEffect g o h.2 (Assn.Entails.refl _) hle
    | frameReg => exact absurd rfl (hR _ hc).1
    | frameLab => exact absurd rfl (hR _ hc).2.1
    | thenReg => exact absurd rfl (hR _ hc).2.2.1
    | thenLab => exact absurd rfl (hR _ hc).2.2.2.1
    | roInv => exact absurd rfl (hR _ hc).2.2.2.2.1
    | eqEffectReg => exact absurd rfl (hR _ hc).2.2.2.2.2.1
    | eqEffectLab => exact absurd rfl (hR _ hc).2.2.2.2.2.2
    | _ => exact absurd hsyn (by decide)

/-- **(S6) Generation.**  With a set of rules that has the structural rules of the block and
neither `ro-inv` nor `eq-effect`, a derivable typing is the conclusion of the block of structural
rules after instances of the rule of its former, whose premises are derivable.  By (S5) and (S13)
the rules `frame` and `then` are first taken out of the derivation; a typing without `eq-effect`
has no equation in its derivation, so nothing is asked of the laws. -/
theorem generation (g : EffectSubst 𝓔) (o : OrderLaws 𝓔) (f : FrameLaw 𝓔)
    (a : ThenLaws 𝓔) (rep : R .thenLab → Represents 𝓔)
    (hS : ∀ c, c.isGen = true → R c) (hI : ¬ R .roInv) (hE : ¬ R .eqEffectReg)
    (hE' : ¬ R .eqEffectLab) {j : Judg I 𝓔} (h : On Sg 𝓔 R j) :
    Gen Sg R (On Sg 𝓔 R) j := by
  have hsub : ∀ c, Rule.NoThen (Rule.NoFrame R) c → R c := fun c hc => by
    rcases hc with hc | rfl | ⟨he, _⟩
    · exact hc.1.1
    · exact hS _ rfl
    · exact (he.elim (fun h => hE h.1) (fun h => hE' h.1)).elim
  have h' := gen_reduced g o (R := Rule.NoThen (Rule.NoFrame R)) (fun c hc => by
    rcases hc with hc | rfl | ⟨he, _⟩
    · exact ⟨hc.1.2.1, hc.1.2.2.1, hc.2.1, hc.2.2, fun e => hI (e ▸ hc.1.1),
        fun e => hE (e ▸ hc.1.1), fun e => hE' (e ▸ hc.1.1)⟩
    · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
    · exact (he.elim (fun h => hE h.1) (fun h => hE' h.1)).elim)
    (noThen a (fun hh => rep hh.1) (noFrame f h))
  exact gen_mono hsub (fun _ hj => mono hj hsub) h'

/-- Base §1.7 for the largest permitted set of rules, in both directions. -/
theorem regular_iff_gen (g : EffectSubst 𝓔) (o : OrderLaws 𝓔) (f : FrameLaw 𝓔)
    (a : ThenLaws 𝓔) (rep : Represents 𝓔) {j : Judg I 𝓔} :
    On Sg 𝓔 Regular j ↔ Gen Sg Regular (On Sg 𝓔 Regular) j := by
  have hs : ∀ c, c.isGen = true → Regular c := by
    intro c h
    refine ⟨?_, ?_, ?_⟩ <;> (rintro rfl; exact absurd h (by decide))
  exact ⟨generation g o f a (fun _ => rep) hs (fun h => h.1 rfl)
    (fun h => h.2.1 rfl) (fun h => h.2.2 rfl), gen_toOn o hs⟩

end SSA.BaseStructure.Proofs
