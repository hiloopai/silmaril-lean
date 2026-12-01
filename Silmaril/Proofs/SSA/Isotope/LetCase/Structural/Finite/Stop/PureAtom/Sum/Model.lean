module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Sum.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.Pure.Thms
public import Silmaril.SSA.Isotope.LetIter.Categorical.AbortSequence.Thms
public import Silmaril.SSA.Isotope.LetIter.Categorical.Kleisli.Thms
public import Silmaril.Semantics.NondeterministicTrace.Thms

/-! # Every branch-oracle model is admissible -/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SumProofs

open CategoryTheory
open LocallyNameless (AbortEquiv Derivation Equiv Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open LetIter.Semantics.Categorical
open Stop.Pure (ValidAt)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε}
set_option backward.isDefEq.respectTransparency false

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem sumTy_of_prodTy : (T : Ty α) → ProdTy T → SumTy T
  | .base _, _ => True.intro
  | .unit, _ => True.intro
  | .product A B, h => ⟨sumTy_of_prodTy A h.1, sumTy_of_prodTy B h.2⟩
  | .coprod _ _, h => h.elim
  | .empty, h => h.elim

/-- Product-generated pure results are sum-generated. -/
theorem pureSum_of_product (hpp : PureProduct (α := α) (Φ := Φ) pe) :
    PureSum (α := α) (Φ := Φ) pe :=
  fun f hf => sumTy_of_prodTy _ (hpp f hf)

omit [HasTy Φ (Ty α)] in
theorem oracleTagged_some (o : Oracle Φ) (f : Φ) :
    (T : Ty α) → SumTy T → (tag : Code Φ → Code Φ) → (c : Code Φ) →
      ∃ V, oracleTagged o f T tag c = some V
  | .base _, _, tag, c => ⟨Code.app f (tag c), rfl⟩
  | .unit, _, _, _ => ⟨PUnit.unit, rfl⟩
  | .product A B, h, tag, c => by
    obtain ⟨VA, hA⟩ := oracleTagged_some o f A h.1 (fun z => tag (.inl z)) c
    obtain ⟨VB, hB⟩ := oracleTagged_some o f B h.2 (fun z => tag (.inr z)) c
    exact ⟨(VA, VB), by simp [oracleTagged, hA, hB]⟩
  | .coprod A B, h, tag, c => by
    by_cases hb : o f (tag c) = true
    · obtain ⟨VA, hA⟩ := oracleTagged_some o f A h.1 (fun z => tag (.pair (.inl .unit) z)) c
      exact ⟨Sum.inl VA, by simp [oracleTagged, hb, hA]⟩
    · obtain ⟨VB, hB⟩ := oracleTagged_some o f B h.2 (fun z => tag (.pair (.inr .unit) z)) c
      exact ⟨Sum.inr VB, by simp [oracleTagged, hb, hB]⟩
  | .empty, h, _, _ => h.elim

omit [HasTy Φ (Ty α)] in
/-- A sum-generated type always has an oracle answer. -/
theorem oracleValue_some (o : Oracle Φ) (f : Φ) (T : Ty α) (h : SumTy T) (pos : Code Φ) :
    ∃ V, oracleValue o f T pos = some V :=
  oracleTagged_some o f T h id pos

/-- A declared-pure call answers by the oracle. -/
theorem eval_oracle {o : Oracle Φ} {f : Φ} (hf : IsPure pe f)
    (x : CVal α Φ (instrSrc (τ := Ty α) f)) {V : CVal α Φ (instrTrg (τ := Ty α) f)}
    (h : oracleValue o f (instrTrg (τ := Ty α) f) (encode x) = some V) :
    (oracleModel pe o).eval f x = pure V := by
  classical
  simp only [oracleModel, hf, ite_true, h]

theorem eval_oracle_effectful {o : Oracle Φ} {f : Φ} (hf : ¬ IsPure pe f)
    (x : CVal α Φ (instrSrc (τ := Ty α) f)) :
    (oracleModel pe o).eval f x = pending f x := by
  classical
  simp only [oracleModel, hf, ite_false]

omit [HasTy Φ (Ty α)] in
private theorem boundEnv_surjective {n : Nat} (β : BoundCtx (Ty α) n) :
    Function.Surjective (boundEnv (CVal α Φ) (β := β)) := by
  induction β with
  | nil =>
    intro ρ
    exact ⟨PUnit.unit, funext (fun i => i.elim0)⟩
  | @snoc _ β A ih =>
    intro ρ
    obtain ⟨packed, equal⟩ := ih (fun i => ρ i.succ)
    refine ⟨(packed, ρ 0), ?_⟩
    rw [boundEnv_snoc, equal]
    exact funext (Fin.cases rfl (fun _ => rfl))

private theorem oracleArrow_apply (o : Oracle Φ) {n : Nat} {β : BoundCtx (Ty α) n}
    {t : Tm Empty Φ n} {A : Ty α}
    (d : Derivation Φ Γ₀ β t A) (ρ : boundObj (ofTypeModel (CVal α Φ)) β) :
    (denoteOfType (CVal α Φ) (oracleModel (Φ := Φ) pe o) (Morphism.CaseIter.derivation d)).of
      (PUnit.unit, ρ) = orun pe o d (boundEnv (CVal α Φ) ρ) := by
  simp only [denoteOfType_eq, Morphism.CaseIter.denote_derivation, orun]
  congr 1
  funext x
  exact x.elim

/-- Every branch-oracle model belongs to the repaired class at purity test
`pe`: a declared-pure call is a function of its argument. -/
theorem orun_of_validAt (hps : PureSum (α := α) (Φ := Φ) pe) (o : Oracle Φ) {n : Nat}
    {β : BoundCtx (Ty α) n} {t u : Tm Empty Φ n} {A : Ty α}
    {d : Derivation Φ Γ₀ β t A} {e : Derivation Φ Γ₀ β u A}
    (h : ValidAt pe d e) (ρ : BoundEnv (CVal α Φ) β) : orun pe o d ρ = orun pe o e ρ := by
  classical
  let := ofInstructionModel (CVal α Φ) (oracleModel (Φ := Φ) pe o)
  have arrows :
      denoteOfType (CVal α Φ) (oracleModel (Φ := Φ) pe o) (Morphism.CaseIter.derivation d) =
      denoteOfType (CVal α Φ) (oracleModel (Φ := Φ) pe o) (Morphism.CaseIter.derivation e) :=
    h (Kleisli.Adjunction.toKleisli (ofTypeMonad (CObs α Φ))) (ofTypeModel (CVal α Φ))
      (typingCoherent_ofType (ν := Empty) (fun _ : α => Code Φ) (oracleModel (Φ := Φ) pe o))
      (fun _ _ => ⟨rfl, rfl⟩)
      (fun f hf => by
        refine ⟨TypeCat.ofHom (fun x =>
          (oracleValue_some o f _ (hps f hf) (encode x)).choose), ?_⟩
        apply Kleisli.hom_ext
        apply ConcreteCategory.coe_ext
        funext x
        change (oracleModel (Φ := Φ) pe o).eval f x = pure _
        exact eval_oracle hf x (oracleValue_some o f _ (hps f hf) (encode x)).choose_spec)
  obtain ⟨packed, rfl⟩ := boundEnv_surjective β ρ
  rw [← oracleArrow_apply, ← oracleArrow_apply, arrows]

section Runs

variable {o : Oracle Φ} {n : Nat} {β : BoundCtx (Ty α) n}

theorem orun_var (i : Fin n) {B : Ty α} (h : β.get i = B) (ρ : BoundEnv (CVal α Φ) β) :
    orun pe o (varDerivation (Φ := Φ) i h) ρ = pure (cast (congrArg (CVal α Φ) h) (ρ i)) := by
  subst h
  rfl

theorem orun_op_pure {f : Φ} (hf : IsPure pe f) {a : Tm Empty Φ n}
    {ha : Derivation Φ Γ₀ β a (instrSrc (τ := Ty α) f)} {ρ : BoundEnv (CVal α Φ) β}
    {x : CVal α Φ (instrSrc (τ := Ty α) f)} (hx : orun pe o ha ρ = pure x)
    {V : CVal α Φ (instrTrg (τ := Ty α) f)}
    (hV : oracleValue o f (instrTrg (τ := Ty α) f) (encode x) = some V) :
    orun pe o (.op ha) ρ = pure V := by
  change (orun pe o ha ρ >>= (oracleModel pe o).eval f) = _
  rw [hx, pure_bind, eval_oracle hf x hV]

theorem orun_op_effectful {f : Φ} (hf : ¬ IsPure pe f) {a : Tm Empty Φ n}
    {ha : Derivation Φ Γ₀ β a (instrSrc (τ := Ty α) f)} {ρ : BoundEnv (CVal α Φ) β}
    {x : CVal α Φ (instrSrc (τ := Ty α) f)} (hx : orun pe o ha ρ = pure x) :
    orun pe o (.op ha) ρ = pending f x := by
  change (orun pe o ha ρ >>= (oracleModel pe o).eval f) = _
  rw [hx, pure_bind, eval_oracle_effectful hf x]

theorem orun_let₁ {a : Tm Empty Φ n} {b : Tm Empty Φ (n + 1)} {A B : Ty α}
    (ha : Derivation Φ Γ₀ β a A) (hb : Derivation Φ Γ₀ (β.snoc A) b B) (ρ : BoundEnv (CVal α Φ) β) :
    orun pe o (.let₁ ha hb) ρ = (orun pe o ha ρ >>= fun x => orun pe o hb (ρ.snoc x)) :=
  rfl

theorem orun_case_inl {e : Tm Empty Φ n} {l r : Tm Empty Φ (n + 1)} {A B C : Ty α}
    {he : Derivation Φ Γ₀ β e (.coprod A B)} (hl : Derivation Φ Γ₀ (β.snoc A) l C)
    (hr : Derivation Φ Γ₀ (β.snoc B) r C) {ρ : BoundEnv (CVal α Φ) β} {a : CVal α Φ A}
    (h : orun pe o he ρ = pure (Sum.inl a)) :
    orun pe o (.case he hl hr) ρ = orun pe o hl (ρ.snoc a) := by
  simp only [orun, LocallyNameless.Derivation.denote] at h ⊢
  rw [h, pure_bind]
  rfl

theorem orun_case_inr {e : Tm Empty Φ n} {l r : Tm Empty Φ (n + 1)} {A B C : Ty α}
    {he : Derivation Φ Γ₀ β e (.coprod A B)} (hl : Derivation Φ Γ₀ (β.snoc A) l C)
    (hr : Derivation Φ Γ₀ (β.snoc B) r C) {ρ : BoundEnv (CVal α Φ) β} {b : CVal α Φ B}
    (h : orun pe o he ρ = pure (Sum.inr b)) :
    orun pe o (.case he hl hr) ρ = orun pe o hr (ρ.snoc b) := by
  simp only [orun, LocallyNameless.Derivation.denote] at h ⊢
  rw [h, pure_bind]
  rfl

end Runs

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SumProofs
