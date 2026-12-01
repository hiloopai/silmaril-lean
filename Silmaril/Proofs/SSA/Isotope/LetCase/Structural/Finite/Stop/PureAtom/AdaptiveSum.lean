module

public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ReplyQuery

/-! # A sum query whose payload keys later queries

The programs are `case f(arg) of inl a ⇒ bindQueries ql bl | inr b ⇒ bindQueries qr br`.
The branch queries may be keyed on the payload, and none of them uses the
operator `f`. To test the left branch at an environment `σ.snoc v`, the
prefix choice is overridden at the key of `f(arg)` to answer `inl v`. The
branches never call `f`, so their runs in the overridden model are their runs
in the original one (`mrun_congr_avoid`). Hence `ChoiceRuns` holds for each
branch, and `lists_reflect_runs` applies to it.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.AdaptiveSumProofs

open LocallyNameless (AbortEquiv Derivation Pure Refinement Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Stop.Pure (ValidAt validAt_of_abortEquiv)
open SumPayloadProofs (pinChoice)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε}
set_option backward.isDefEq.respectTransparency false

/-- No call of `f` occurs. -/
@[expose] def Avoids (f : Φ) : {n : Nat} → Tm Empty Φ n → Prop
  | _, .fv _ => True
  | _, .bv _ => True
  | _, .unit => True
  | _, .op g a => g ≠ f ∧ Avoids f a
  | _, .let₁ a b => Avoids f a ∧ Avoids f b
  | _, .pair a b => Avoids f a ∧ Avoids f b
  | _, .let₂ a b => Avoids f a ∧ Avoids f b
  | _, .inl a => Avoids f a
  | _, .inr a => Avoids f a
  | _, .case e l r => Avoids f e ∧ Avoids f l ∧ Avoids f r
  | _, .abort a => Avoids f a

section Avoid

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem symbol_avoids (f : Φ) {n : Nat} {Δ : BoundCtx (Ty α) n} {A : Ty α} (s : Symbol Δ A) :
    Avoids f (s.term : Tm Empty Φ n) := by
  induction s with
  | var => trivial
  | unit => trivial
  | pair _ _ iha ihb => exact ⟨iha, ihb⟩
  | inl _ ih => exact ih
  | inr _ ih => exact ih

/-- A product-calling term never calls a declared-pure primitive with a
non-product result. -/
theorem prodCalls_avoids {f : Φ} (hf : IsPure pe f) (hT : ¬ ProdTy (instrTrg (τ := Ty α) f)) :
    {n : Nat} → (t : Tm Empty Φ n) → ProdCalls (α := α) pe t → Avoids f t
  | _, .fv _, _ => trivial
  | _, .bv _, _ => trivial
  | _, .unit, _ => trivial
  | _, .op g a, h => ⟨fun e => by subst e; exact hT (h.1 hf), prodCalls_avoids hf hT a h.2⟩
  | _, .let₁ a b, h => ⟨prodCalls_avoids hf hT a h.1, prodCalls_avoids hf hT b h.2⟩
  | _, .pair a b, h => ⟨prodCalls_avoids hf hT a h.1, prodCalls_avoids hf hT b h.2⟩
  | _, .let₂ a b, h => ⟨prodCalls_avoids hf hT a h.1, prodCalls_avoids hf hT b h.2⟩
  | _, .inl a, h => prodCalls_avoids hf hT a h
  | _, .inr a, h => prodCalls_avoids hf hT a h
  | _, .case e l r, h =>
    ⟨prodCalls_avoids hf hT e h.1, prodCalls_avoids hf hT l h.2.1, prodCalls_avoids hf hT r h.2.2⟩
  | _, .abort a, h => prodCalls_avoids hf hT a h

omit [HasEff Φ ε] in
theorem bind_avoids (f : Φ) {n : Nat} {Δ : BoundCtx (Ty α) n} : {k : Nat} →
    (q : Fin k → Query Φ Δ) → (∀ i, (q i).op ≠ f) → {body : Tm Empty Φ (n + k)} →
      Avoids f body → Avoids f (bindQueries q body)
  | 0, _, _, _, h => h
  | _ + 1, q, hq, _, h => bind_avoids f (fun i => q i.castSucc) (fun i => hq i.castSucc)
      ⟨⟨hq _, symbol_avoids f _⟩, h⟩

omit [HasEff Φ ε] in
/-- Models agreeing away from `f` run terms that avoid `f` alike. -/
theorem mrun_congr_avoid {f : Φ}
    {M M' : Isotope.Semantics.InstructionModel (CVal α Φ) Φ (CObs α Φ)}
    (hagree : ∀ g, g ≠ f → ∀ x, M.eval g x = M'.eval g x)
    {n : Nat} {β : BoundCtx (Ty α) n} {t : Tm Empty Φ n} {A : Ty α} (d : Derivation Φ Γ₀ β t A) :
    Avoids f t → ∀ ρ : BoundEnv (CVal α Φ) β, mrun M d ρ = mrun M' d ρ := by
  induction d with
  | fv => intro _ _; rfl
  | bv => intro _ _; rfl
  | unit => intro _ _; rfl
  | @op _ _ g _ _ ih =>
    intro hn ρ
    unfold mrun at ih ⊢
    simp only [LocallyNameless.Derivation.denote, ih hn.2 ρ]
    congr 1
    funext x
    exact hagree g hn.1 x
  | let₁ _ _ iha ihb =>
    intro hn ρ
    unfold mrun at iha ihb ⊢
    simp only [LocallyNameless.Derivation.denote, iha hn.1 ρ]
    congr 1
    funext x
    exact ihb hn.2 _
  | pair _ _ iha ihb =>
    intro hn ρ
    unfold mrun at iha ihb ⊢
    simp only [LocallyNameless.Derivation.denote, iha hn.1 ρ, ihb hn.2 ρ]
  | let₂ _ _ iha ihb =>
    intro hn ρ
    unfold mrun at iha ihb ⊢
    simp only [LocallyNameless.Derivation.denote, iha hn.1 ρ]
    congr 1
    funext x
    exact ihb hn.2 _
  | inl _ ih | inr _ ih | abort _ ih =>
    intro hn ρ
    unfold mrun at ih ⊢
    simp only [LocallyNameless.Derivation.denote, ih hn ρ]
  | case _ _ _ ihe ihl ihr =>
    intro hn ρ
    unfold mrun at ihe ihl ihr ⊢
    simp only [LocallyNameless.Derivation.denote, ihe hn.1 ρ]
    congr 1
    funext v
    split
    · exact ihl hn.2.1 _
    · exact ihr hn.2.2 _

/-- Overriding the choice at one key of `f` changes no other operator. -/
theorem pin_agree (ch : Choice α Φ) (f : Φ) (c₀ : Code Φ)
    (val : CVal α Φ (instrTrg (τ := Ty α) f)) (g : Φ) (hg : g ≠ f)
    (x : CVal α Φ (instrSrc (τ := Ty α) g)) :
    (choiceModel pe (pinChoice ch f c₀ val)).eval g x = (choiceModel pe ch).eval g x := by
  have hpin : pinChoice ch f c₀ val g (encode x) = ch g (encode x) :=
    SumPayloadProofs.pinChoice_other _ _ _ _ (fun h => hg h.1)
  simp only [choiceModel, hpin]

theorem pin_total {ch : Choice α Φ} (htot : ChoiceTotal pe ch) (f : Φ) (c₀ : Code Φ)
    (val : CVal α Φ (instrTrg (τ := Ty α) f)) : ChoiceTotal pe (pinChoice ch f c₀ val) := by
  intro g hg hT c
  by_cases h : g = f ∧ c = c₀
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨val, SumPayloadProofs.pinChoice_self _ _ _ _⟩
  · rw [SumPayloadProofs.pinChoice_other _ _ _ _ h]
    exact htot g hg hT c

end Avoid

section Branch

variable {n : Nat} {Δ : BoundCtx (Ty α) n} {f : Φ} {A B C : Ty α}
  {l l' r r' : Tm Empty Φ (n + 1)}

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
private theorem env_snoc_eta {R : Ty α} (ρ : BoundEnv (CVal α Φ) (Δ.snoc R)) :
    ρ = BoundEnv.snoc (fun i => ρ i.succ) (ρ 0) :=
  funext (Fin.cases rfl (fun _ => rfl))

/-- **Payload override.** A valid case on a pure sum query gives equal runs
of the left branches in every admissible choice model, at every payload,
when the branches avoid the query's operator. -/
theorem branch_runs_inl (hf : IsPure pe f) (htrg : instrTrg (τ := Ty α) f = .coprod A B)
    (arg : Symbol Δ (instrSrc (τ := Ty α) f))
    {dl : Derivation Φ Γ₀ (Δ.snoc A) l C} {dl' : Derivation Φ Γ₀ (Δ.snoc A) l' C}
    {dr : Derivation Φ Γ₀ (Δ.snoc B) r C} {dr' : Derivation Φ Γ₀ (Δ.snoc B) r' C}
    (hl : Avoids f l) (hl' : Avoids f l')
    (h : ValidAt pe (.case (opDerivation htrg arg.derivation) dl dr)
      (.case (opDerivation htrg arg.derivation) dl' dr')) : ChoiceRuns pe dl dl' := by
  have hnot : ¬ ProdTy (instrTrg (τ := Ty α) f) := fun h => by rw [htrg] at h; exact h
  intro ch htot σ' _
  rw [env_snoc_eta σ']
  let σ : BoundEnv (CVal α Φ) Δ := fun i => σ' i.succ
  let ch' := pinChoice ch f (encode ((Free.ofSymbol (Φ := Φ) (pe := pe) arg).eval σ))
    (cast (congrArg (CVal α Φ) htrg.symm) (Sum.inl (σ' 0)))
  have pinned := SumPayloadProofs.eval_choice_sum (ch := ch') hf hnot
    ((Free.ofSymbol (Φ := Φ) (pe := pe) arg).eval σ) (SumPayloadProofs.pinChoice_self _ _ _ _)
  have run := SumPayloadProofs.mrun_of_validAt (M := choiceModel pe ch')
    (SumPayloadProofs.choice_pure (pin_total htot _ _ _)) h σ
  rw [SumPayloadProofs.mrun_query_inl htrg arg dl dr σ pinned,
    SumPayloadProofs.mrun_query_inl htrg arg dl' dr' σ pinned] at run
  have agree := fun g hg x => pin_agree (pe := pe) ch f
    (encode ((Free.ofSymbol (Φ := Φ) (pe := pe) arg).eval σ))
    (cast (congrArg (CVal α Φ) htrg.symm) (Sum.inl (σ' 0))) g hg x
  rwa [mrun_congr_avoid agree dl hl, mrun_congr_avoid agree dl' hl'] at run

theorem branch_runs_inr (hf : IsPure pe f) (htrg : instrTrg (τ := Ty α) f = .coprod A B)
    (arg : Symbol Δ (instrSrc (τ := Ty α) f))
    {dl : Derivation Φ Γ₀ (Δ.snoc A) l C} {dl' : Derivation Φ Γ₀ (Δ.snoc A) l' C}
    {dr : Derivation Φ Γ₀ (Δ.snoc B) r C} {dr' : Derivation Φ Γ₀ (Δ.snoc B) r' C}
    (hr : Avoids f r) (hr' : Avoids f r')
    (h : ValidAt pe (.case (opDerivation htrg arg.derivation) dl dr)
      (.case (opDerivation htrg arg.derivation) dl' dr')) : ChoiceRuns pe dr dr' := by
  have hnot : ¬ ProdTy (instrTrg (τ := Ty α) f) := fun h => by rw [htrg] at h; exact h
  intro ch htot σ' _
  rw [env_snoc_eta σ']
  let σ : BoundEnv (CVal α Φ) Δ := fun i => σ' i.succ
  let ch' := pinChoice ch f (encode ((Free.ofSymbol (Φ := Φ) (pe := pe) arg).eval σ))
    (cast (congrArg (CVal α Φ) htrg.symm) (Sum.inr (σ' 0)))
  have pinned := SumPayloadProofs.eval_choice_sum (ch := ch') hf hnot
    ((Free.ofSymbol (Φ := Φ) (pe := pe) arg).eval σ) (SumPayloadProofs.pinChoice_self _ _ _ _)
  have run := SumPayloadProofs.mrun_of_validAt (M := choiceModel pe ch')
    (SumPayloadProofs.choice_pure (pin_total htot _ _ _)) h σ
  rw [SumPayloadProofs.mrun_query_inr htrg arg dl dr σ pinned,
    SumPayloadProofs.mrun_query_inr htrg arg dl' dr' σ pinned] at run
  have agree := fun g hg x => pin_agree (pe := pe) ch f
    (encode ((Free.ofSymbol (Φ := Φ) (pe := pe) arg).eval σ))
    (cast (congrArg (CVal α Φ) htrg.symm) (Sum.inr (σ' 0))) g hg x
  rwa [mrun_congr_avoid agree dr hr, mrun_congr_avoid agree dr' hr'] at run

end Branch

section Reflect

variable {n : Nat} {Δ : BoundCtx (Ty α) n} {f : Φ} {A B C : Ty α}

/-- **Payload-keyed queries after a sum query.** Consider a case on a fixed
declared-pure sum query `f(arg)` whose branches bind their own lists of fixed
queries. The left branch's queries are over `Δ` and the payload. None of
them uses `f`, all have non-product results, and the bodies are
product-calling. Such programs are valid-equal only if natively equal. -/
theorem sumCase_lists_reflect (hps : PureSum (α := α) (Φ := Φ) pe) (hf : IsPure pe f)
    (htrg : instrTrg (τ := Ty α) f = .coprod A B) (arg : Symbol Δ (instrSrc (τ := Ty α) f))
    {kl kl' kr kr' : Nat} (ql : Fin kl → Query Φ (Δ.snoc A)) (ql' : Fin kl' → Query Φ (Δ.snoc A))
    (qr : Fin kr → Query Φ (Δ.snoc B)) (qr' : Fin kr' → Query Φ (Δ.snoc B))
    (hql : ∀ i, (ql i).op ≠ f ∧ IsPure pe (ql i).op ∧ ¬ ProdTy (instrTrg (τ := Ty α) (ql i).op))
    (hql' : ∀ i, (ql' i).op ≠ f ∧ IsPure pe (ql' i).op ∧ ¬ ProdTy (instrTrg (τ := Ty α) (ql' i).op))
    (hqr : ∀ i, (qr i).op ≠ f ∧ IsPure pe (qr i).op ∧ ¬ ProdTy (instrTrg (τ := Ty α) (qr i).op))
    (hqr' : ∀ i, (qr' i).op ≠ f ∧ IsPure pe (qr' i).op ∧ ¬ ProdTy (instrTrg (τ := Ty α) (qr' i).op))
    {bl : Tm Empty Φ (n + 1 + kl)} {bl' : Tm Empty Φ (n + 1 + kl')}
    {br : Tm Empty Φ (n + 1 + kr)} {br' : Tm Empty Φ (n + 1 + kr')}
    (dl : Derivation Φ Γ₀ (answerCtx _ ql) bl C) (dl' : Derivation Φ Γ₀ (answerCtx _ ql') bl' C)
    (dr : Derivation Φ Γ₀ (answerCtx _ qr) br C) (dr' : Derivation Φ Γ₀ (answerCtx _ qr') br' C)
    (hbl : ProdCalls (α := α) pe bl) (hbl' : ProdCalls (α := α) pe bl')
    (hbr : ProdCalls (α := α) pe br) (hbr' : ProdCalls (α := α) pe br')
    (h : ValidAt pe (.case (opDerivation htrg arg.derivation) (bindDerivation ql dl) (bindDerivation qr dr))
      (.case (opDerivation htrg arg.derivation) (bindDerivation ql' dl') (bindDerivation qr' dr'))) :
    AbortEquiv pe Γ₀ Δ (.case (.op f arg.term) (bindQueries ql bl) (bindQueries qr br))
      (.case (.op f arg.term) (bindQueries ql' bl') (bindQueries qr' br')) C := by
  have hnot : ¬ ProdTy (instrTrg (τ := Ty α) f) := fun h => by rw [htrg] at h; exact h
  have av := fun {m : Nat} {Γ : BoundCtx (Ty α) m} {k : Nat} (q : Fin k → Query Φ Γ)
      (hq : ∀ i, (q i).op ≠ f ∧ IsPure pe (q i).op ∧ ¬ ProdTy (instrTrg (τ := Ty α) (q i).op))
      {b : Tm Empty Φ (m + k)} (hb : ProdCalls (α := α) pe b) =>
    bind_avoids f q (fun i => (hq i).1) (prodCalls_avoids hf hnot b hb)
  have left := ReplyQueryProofs.lists_reflect_runs hps ql ql' (fun i => (hql i).2.1)
    (fun i => (hql i).2.2) (fun i => (hql' i).2.1) (fun i => (hql' i).2.2) dl dl' hbl hbl'
    (branch_runs_inl hf htrg arg (av ql hql hbl) (av ql' hql' hbl') h)
  have right := ReplyQueryProofs.lists_reflect_runs hps qr qr' (fun i => (hqr i).2.1)
    (fun i => (hqr i).2.2) (fun i => (hqr' i).2.1) (fun i => (hqr' i).2.2) dr dr' hbr hbr'
    (branch_runs_inr hf htrg arg (av qr hqr hbr) (av qr' hqr' hbr') h)
  exact Refinement.case (Refinement.refl (opDerivation htrg arg.derivation).toHasType) left right

theorem sumCase_lists_iff (hps : PureSum (α := α) (Φ := Φ) pe) (hf : IsPure pe f)
    (htrg : instrTrg (τ := Ty α) f = .coprod A B) (arg : Symbol Δ (instrSrc (τ := Ty α) f))
    {kl kl' kr kr' : Nat} (ql : Fin kl → Query Φ (Δ.snoc A)) (ql' : Fin kl' → Query Φ (Δ.snoc A))
    (qr : Fin kr → Query Φ (Δ.snoc B)) (qr' : Fin kr' → Query Φ (Δ.snoc B))
    (hql : ∀ i, (ql i).op ≠ f ∧ IsPure pe (ql i).op ∧ ¬ ProdTy (instrTrg (τ := Ty α) (ql i).op))
    (hql' : ∀ i, (ql' i).op ≠ f ∧ IsPure pe (ql' i).op ∧ ¬ ProdTy (instrTrg (τ := Ty α) (ql' i).op))
    (hqr : ∀ i, (qr i).op ≠ f ∧ IsPure pe (qr i).op ∧ ¬ ProdTy (instrTrg (τ := Ty α) (qr i).op))
    (hqr' : ∀ i, (qr' i).op ≠ f ∧ IsPure pe (qr' i).op ∧ ¬ ProdTy (instrTrg (τ := Ty α) (qr' i).op))
    {bl : Tm Empty Φ (n + 1 + kl)} {bl' : Tm Empty Φ (n + 1 + kl')}
    {br : Tm Empty Φ (n + 1 + kr)} {br' : Tm Empty Φ (n + 1 + kr')}
    (dl : Derivation Φ Γ₀ (answerCtx _ ql) bl C) (dl' : Derivation Φ Γ₀ (answerCtx _ ql') bl' C)
    (dr : Derivation Φ Γ₀ (answerCtx _ qr) br C) (dr' : Derivation Φ Γ₀ (answerCtx _ qr') br' C)
    (hbl : ProdCalls (α := α) pe bl) (hbl' : ProdCalls (α := α) pe bl')
    (hbr : ProdCalls (α := α) pe br) (hbr' : ProdCalls (α := α) pe br') :
    AbortEquiv pe Γ₀ Δ (.case (.op f arg.term) (bindQueries ql bl) (bindQueries qr br))
        (.case (.op f arg.term) (bindQueries ql' bl') (bindQueries qr' br')) C ↔
      ValidAt pe (.case (opDerivation htrg arg.derivation) (bindDerivation ql dl) (bindDerivation qr dr))
        (.case (opDerivation htrg arg.derivation) (bindDerivation ql' dl') (bindDerivation qr' dr')) :=
  ⟨fun h => validAt_of_abortEquiv _ _ h,
    sumCase_lists_reflect hps hf htrg arg ql ql' qr qr' hql hql' hqr hqr' dl dl' dr dr'
      hbl hbl' hbr hbr'⟩

end Reflect

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.AdaptiveSumProofs
