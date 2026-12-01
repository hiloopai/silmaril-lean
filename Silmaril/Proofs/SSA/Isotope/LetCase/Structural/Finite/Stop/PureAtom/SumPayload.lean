module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SumPayload.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ProdCalls
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.General

/-! # One pure sum query with product-generated payloads -/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SumPayloadProofs

open CategoryTheory
open LocallyNameless (AbortEquiv Derivation Equiv HasType Pure Refinement Tm)
open Reply (Γ₀ specialize)
open Silmaril.Isotope.Semantics (BoundEnv)
open LetIter.Semantics.Categorical
open Stop.Pure (ValidAt validAt_of_abortEquiv)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε}
set_option backward.isDefEq.respectTransparency false

section Generic

variable {M : Isotope.Semantics.InstructionModel (CVal α Φ) Φ (CObs α Φ)}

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

omit [HasEff Φ ε] in
private theorem arrow_apply {n : Nat} {β : BoundCtx (Ty α) n} {t : Tm Empty Φ n} {A : Ty α}
    (d : Derivation Φ Γ₀ β t A) (ρ : boundObj (ofTypeModel (CVal α Φ)) β) :
    (denoteOfType (CVal α Φ) M (Morphism.CaseIter.derivation d)).of (PUnit.unit, ρ) =
      mrun M d (boundEnv (CVal α Φ) ρ) := by
  simp only [denoteOfType_eq, Morphism.CaseIter.denote_derivation, mrun]
  congr 1
  funext x
  exact x.elim

/-- Any code-valued model whose declared-pure primitives act as functions is
admissible at `pe`. -/
theorem mrun_of_validAt
    (hpure : ∀ f, IsPure pe f → ∃ g : CVal α Φ (instrSrc (τ := Ty α) f) →
      CVal α Φ (instrTrg (τ := Ty α) f), ∀ x, M.eval f x = pure (g x))
    {n : Nat} {β : BoundCtx (Ty α) n} {t u : Tm Empty Φ n} {A : Ty α}
    {d : Derivation Φ Γ₀ β t A} {e : Derivation Φ Γ₀ β u A}
    (h : ValidAt pe d e) (ρ : BoundEnv (CVal α Φ) β) : mrun M d ρ = mrun M e ρ := by
  classical
  let := ofInstructionModel (CVal α Φ) M
  have arrows : denoteOfType (CVal α Φ) M (Morphism.CaseIter.derivation d) =
      denoteOfType (CVal α Φ) M (Morphism.CaseIter.derivation e) :=
    h (Kleisli.Adjunction.toKleisli (ofTypeMonad (CObs α Φ))) (ofTypeModel (CVal α Φ))
      (typingCoherent_ofType (ν := Empty) (fun _ : α => Code Φ) M)
      (fun _ _ => ⟨rfl, rfl⟩)
      (fun f hf => by
        refine ⟨TypeCat.ofHom (hpure f hf).choose, ?_⟩
        apply Kleisli.hom_ext
        apply ConcreteCategory.coe_ext
        funext x
        change M.eval f x = pure _
        exact (hpure f hf).choose_spec x)
  obtain ⟨packed, rfl⟩ := boundEnv_surjective β ρ
  rw [← arrow_apply, ← arrow_apply, arrows]

/-- Two models agreeing on every primitive a `ProdCalls` term may call give
the same runs. -/
theorem mrun_congr {M' : Isotope.Semantics.InstructionModel (CVal α Φ) Φ (CObs α Φ)}
    (hagree : ∀ f, (IsPure pe f → ProdTy (instrTrg (τ := Ty α) f)) → ∀ x, M.eval f x = M'.eval f x)
    {n : Nat} {β : BoundCtx (Ty α) n} {t : Tm Empty Φ n} {A : Ty α} (d : Derivation Φ Γ₀ β t A) :
    ProdCalls (α := α) pe t → ∀ ρ : BoundEnv (CVal α Φ) β, mrun M d ρ = mrun M' d ρ := by
  induction d with
  | fv => intro _ _; rfl
  | bv => intro _ _; rfl
  | unit => intro _ _; rfl
  | @op _ _ f _ _ ih =>
    intro hn ρ
    unfold mrun at ih ⊢
    simp only [LocallyNameless.Derivation.denote, ih hn.2 ρ]
    congr 1
    funext x
    exact hagree f hn.1 x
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

omit [HasEff Φ ε] in
theorem mrun_var {n : Nat} {β : BoundCtx (Ty α) n} (i : Fin n) {B : Ty α} (h : β.get i = B)
    (ρ : BoundEnv (CVal α Φ) β) :
    mrun M (varDerivation (Φ := Φ) i h) ρ = pure (cast (congrArg (CVal α Φ) h) (ρ i)) := by
  subst h
  rfl

theorem mrun_symbol {n : Nat} {Δ : BoundCtx (Ty α) n} {A : Ty α}
    (a : Symbol Δ A) (ρ : BoundEnv (CVal α Φ) Δ) :
    mrun M (a.derivation (Φ := Φ)) ρ = pure ((Free.ofSymbol (Φ := Φ) (pe := pe) a).eval ρ) := by
  induction a with
  | var i _ h => exact mrun_var i h ρ
  | unit => rfl
  | pair a b ha hb =>
    change (mrun M a.derivation ρ >>= fun x => mrun M b.derivation ρ >>= fun y => pure (x, y)) = _
    rw [ha, hb, pure_bind, pure_bind]
    rfl
  | inl a ih =>
    change (mrun M a.derivation ρ >>= fun x => pure (Sum.inl x)) = _
    rw [ih, pure_bind]
    rfl
  | inr a ih =>
    change (mrun M a.derivation ρ >>= fun x => pure (Sum.inr x)) = _
    rw [ih, pure_bind]
    rfl

omit [HasEff Φ ε] in
theorem mrun_case_inl {n : Nat} {β : BoundCtx (Ty α) n} {e : Tm Empty Φ n}
    {l r : Tm Empty Φ (n + 1)} {A B C : Ty α}
    {he : Derivation Φ Γ₀ β e (.coprod A B)} (hl : Derivation Φ Γ₀ (β.snoc A) l C)
    (hr : Derivation Φ Γ₀ (β.snoc B) r C) {ρ : BoundEnv (CVal α Φ) β} {a : CVal α Φ A}
    (h : mrun M he ρ = pure (Sum.inl a)) :
    mrun M (.case he hl hr) ρ = mrun M hl (ρ.snoc a) := by
  simp only [mrun, LocallyNameless.Derivation.denote] at h ⊢
  rw [h, pure_bind]
  rfl

omit [HasEff Φ ε] in
theorem mrun_case_inr {n : Nat} {β : BoundCtx (Ty α) n} {e : Tm Empty Φ n}
    {l r : Tm Empty Φ (n + 1)} {A B C : Ty α}
    {he : Derivation Φ Γ₀ β e (.coprod A B)} (hl : Derivation Φ Γ₀ (β.snoc A) l C)
    (hr : Derivation Φ Γ₀ (β.snoc B) r C) {ρ : BoundEnv (CVal α Φ) β} {b : CVal α Φ B}
    (h : mrun M he ρ = pure (Sum.inr b)) :
    mrun M (.case he hl hr) ρ = mrun M hr (ρ.snoc b) := by
  simp only [mrun, LocallyNameless.Derivation.denote] at h ⊢
  rw [h, pure_bind]
  rfl

omit [HasEff Φ ε] in
/-- A call cast to an equal result type runs as the cast call. -/
theorem mrun_opDerivation {n : Nat} {Δ : BoundCtx (Ty α) n} {f : Φ} {a : Tm Empty Φ n}
    {B : Ty α} (h : instrTrg (τ := Ty α) f = B)
    (d : Derivation Φ Γ₀ Δ a (instrSrc (τ := Ty α) f)) (ρ : BoundEnv (CVal α Φ) Δ)
    {x : CVal α Φ (instrSrc (τ := Ty α) f)} (hx : mrun M d ρ = pure x)
    {v : CVal α Φ B} (hv : M.eval f x = pure (cast (congrArg (CVal α Φ) h.symm) v)) :
    mrun M (opDerivation h d) ρ = pure v := by
  subst h
  change (mrun M d ρ >>= M.eval f) = _
  rw [hx, pure_bind, hv]
  rfl

end Generic

section Choice

variable {ch : Choice α Φ}

/-- A pure product-result call answers by its code-model value. -/
theorem eval_choice_prod {f : Φ} (hf : IsPure pe f) (hT : ProdTy (instrTrg (τ := Ty α) f))
    (x : CVal α Φ (instrSrc (τ := Ty α) f)) {V : CVal α Φ (instrTrg (τ := Ty α) f)}
    (h : pureValue (instrTrg (τ := Ty α) f)
      (fun _ p => Code.app f (pathTag p (encode x))) = some V) :
    (choiceModel pe ch).eval f x = pure V := by
  classical
  simp only [choiceModel, hf, hT, ite_true, h]

/-- Any other pure call answers by the choice, as a function of its query. -/
theorem eval_choice_sum {f : Φ} (hf : IsPure pe f) (hT : ¬ ProdTy (instrTrg (τ := Ty α) f))
    (x : CVal α Φ (instrSrc (τ := Ty α) f)) {V : CVal α Φ (instrTrg (τ := Ty α) f)}
    (h : ch f (encode x) = some V) : (choiceModel pe ch).eval f x = pure V := by
  classical
  simp only [choiceModel, hf, hT, ite_true, ite_false, h]

theorem eval_choice_effectful {f : Φ} (hf : ¬ IsPure pe f)
    (x : CVal α Φ (instrSrc (τ := Ty α) f)) : (choiceModel pe ch).eval f x = pending f x := by
  classical
  simp only [choiceModel, hf, ite_false]

/-- A choice answering every pure call outside the product fragment makes
every declared-pure primitive a function. -/
theorem choice_pure
    (htot : ∀ f, IsPure pe f → ¬ ProdTy (instrTrg (τ := Ty α) f) → ∀ c, ∃ V, ch f c = some V)
    (f : Φ) (hf : IsPure pe f) : ∃ g : CVal α Φ (instrSrc (τ := Ty α) f) →
      CVal α Φ (instrTrg (τ := Ty α) f), ∀ x, (choiceModel pe ch).eval f x = pure (g x) := by
  by_cases hT : ProdTy (instrTrg (τ := Ty α) f)
  · exact ⟨fun x => (PureAtomProofs.pureValue_some _ hT
        (fun _ p => Code.app f (pathTag p (encode x)))).choose,
      fun x => eval_choice_prod hf hT x (PureAtomProofs.pureValue_some _ hT
        (fun _ p => Code.app f (pathTag p (encode x)))).choose_spec.1⟩
  · exact ⟨fun x => (htot f hf hT (encode x)).choose,
      fun x => eval_choice_sum hf hT x (htot f hf hT (encode x)).choose_spec⟩

variable {ε₂ : Type} [HasEff Φ ε₂] {p₂ : ε₂}
  (hres : ∀ f : Φ, IsPure p₂ f ↔ IsPure pe f ∧ ProdTy (instrTrg (τ := Ty α) f))
include hres

/-- Outside declared-pure sum calls, a choice model is the restricted code
model. -/
theorem choice_agree (f : Φ) (hprod : IsPure pe f → ProdTy (instrTrg (τ := Ty α) f))
    (x : CVal α Φ (instrSrc (τ := Ty α) f)) :
    (choiceModel pe ch).eval f x = (codeModel p₂).eval f x := by
  by_cases hf : IsPure pe f
  · have hT := hprod hf
    obtain ⟨V, hV, _⟩ := PureAtomProofs.pureValue_some _ hT
      (fun _ p => Code.app f (pathTag p (encode x)))
    exact (eval_choice_prod hf hT x hV).trans
      (PureAtomProofs.eval_pure_of ((hres f).mpr ⟨hf, hT⟩) x hV).symm
  · exact (eval_choice_effectful hf x).trans
      (PureAtomProofs.eval_effectful (fun h => hf ((hres f).mp h).1) x).symm

/-- A product-calling term runs in every choice model as in the restricted
code model. -/
theorem mrun_choice {n : Nat} {β : BoundCtx (Ty α) n} {t : Tm Empty Φ n} {A : Ty α}
    (d : Derivation Φ Γ₀ β t A) (ht : ProdCalls (α := α) pe t) (ρ : BoundEnv (CVal α Φ) β) :
    mrun (choiceModel pe ch) d ρ = crun p₂ d ρ :=
  mrun_congr (fun f hprod x => choice_agree hres f hprod x) d ht ρ

end Choice

section Pin

/-- The default choice: every sum node takes its left summand. -/
noncomputable def leftChoice : Choice α Φ :=
  fun f c => oracleValue (fun _ _ => true) f (instrTrg (τ := Ty α) f) c

open Classical in
/-- Answer the query `(f, c₀)` with `val`, and every other query as `dflt`. -/
noncomputable def pinChoice (dflt : Choice α Φ) (f : Φ) (c₀ : Code Φ)
    (val : CVal α Φ (instrTrg (τ := Ty α) f)) : Choice α Φ :=
  fun g c => if c = c₀ then
      (if h : g = f then
        some (cast (congrArg (fun g => CVal α Φ (instrTrg (τ := Ty α) g)) h.symm) val)
      else dflt g c)
    else dflt g c

omit [HasEff Φ ε] in
theorem pinChoice_self (dflt : Choice α Φ) (f : Φ) (c₀ : Code Φ)
    (val : CVal α Φ (instrTrg (τ := Ty α) f)) : pinChoice dflt f c₀ val f c₀ = some val := by
  simp only [pinChoice, ite_true, dite_true, cast_eq]

omit [HasEff Φ ε] in
theorem pinChoice_other (dflt : Choice α Φ) (f : Φ) (c₀ : Code Φ)
    (val : CVal α Φ (instrTrg (τ := Ty α) f)) {g : Φ} {c : Code Φ} (h : ¬ (g = f ∧ c = c₀)) :
    pinChoice dflt f c₀ val g c = dflt g c := by
  classical
  unfold pinChoice
  split
  · next hc =>
    split
    · next hg => exact absurd ⟨hg, hc⟩ h
    · rfl
  · rfl

theorem leftChoice_total (hps : PureSum (α := α) (Φ := Φ) pe) (f : Φ) (hf : IsPure pe f)
    (c : Code Φ) : ∃ V, (leftChoice (α := α)) f c = some V :=
  SumProofs.oracleValue_some _ f _ (hps f hf) c

theorem pinChoice_total {dflt : Choice α Φ}
    (htot : ∀ g, IsPure pe g → ∀ c, ∃ V, dflt g c = some V) (f : Φ) (c₀ : Code Φ)
    (val : CVal α Φ (instrTrg (τ := Ty α) f)) (g : Φ) (hg : IsPure pe g) (c : Code Φ) :
    ∃ V, pinChoice dflt f c₀ val g c = some V := by
  classical
  unfold pinChoice
  split
  · split
    · exact ⟨_, rfl⟩
    · exact htot g hg c
  · exact htot g hg c

end Pin

section Reflect

variable {n : Nat} {Δ : BoundCtx (Ty α) n} {f : Φ} {A B C : Ty α}
  {l l' : Tm Empty Φ (n + 1)} {r r' : Tm Empty Φ (n + 1)}
  {M : Isotope.Semantics.InstructionModel (CVal α Φ) Φ (CObs α Φ)}

/-- A case on a sum query runs the left branch at a left answer. -/
theorem mrun_query_inl (htrg : instrTrg (τ := Ty α) f = .coprod A B)
    (arg : Symbol Δ (instrSrc (τ := Ty α) f))
    (dl : Derivation Φ Γ₀ (Δ.snoc A) l C) (dr : Derivation Φ Γ₀ (Δ.snoc B) r C)
    (ρ : BoundEnv (CVal α Φ) Δ) {v : CVal α Φ A}
    (hv : M.eval f ((Free.ofSymbol (Φ := Φ) (pe := pe) arg).eval ρ) =
      pure (cast (congrArg (CVal α Φ) htrg.symm) (Sum.inl v))) :
    mrun M (.case (opDerivation htrg arg.derivation) dl dr) ρ = mrun M dl (ρ.snoc v) :=
  mrun_case_inl dl dr (mrun_opDerivation htrg _ ρ (mrun_symbol (pe := pe) arg ρ) hv)

theorem mrun_query_inr (htrg : instrTrg (τ := Ty α) f = .coprod A B)
    (arg : Symbol Δ (instrSrc (τ := Ty α) f))
    (dl : Derivation Φ Γ₀ (Δ.snoc A) l C) (dr : Derivation Φ Γ₀ (Δ.snoc B) r C)
    (ρ : BoundEnv (CVal α Φ) Δ) {v : CVal α Φ B}
    (hv : M.eval f ((Free.ofSymbol (Φ := Φ) (pe := pe) arg).eval ρ) =
      pure (cast (congrArg (CVal α Φ) htrg.symm) (Sum.inr v))) :
    mrun M (.case (opDerivation htrg arg.derivation) dl dr) ρ = mrun M dr (ρ.snoc v) :=
  mrun_case_inr dl dr (mrun_opDerivation htrg _ ρ (mrun_symbol (pe := pe) arg ρ) hv)

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
private theorem env_snoc_eta {n : Nat} {Δ : BoundCtx (Ty α) n} {A : Ty α}
    (ρ : BoundEnv (CVal α Φ) (Δ.snoc A)) :
    ρ = BoundEnv.snoc (fun i => ρ i.succ) (ρ 0) :=
  funext (Fin.cases rfl (fun _ => rfl))

/-- Validity of a case on one declared-pure sum query fixes each branch at
every payload: a choice model may pin the query to any value of either
summand. -/
theorem branches_of_validAt (hps : PureSum (α := α) (Φ := Φ) pe) (hf : IsPure pe f)
    (htrg : instrTrg (τ := Ty α) f = .coprod A B) (arg : Symbol Δ (instrSrc (τ := Ty α) f))
    {dl : Derivation Φ Γ₀ (Δ.snoc A) l C} {dl' : Derivation Φ Γ₀ (Δ.snoc A) l' C}
    {dr : Derivation Φ Γ₀ (Δ.snoc B) r C} {dr' : Derivation Φ Γ₀ (Δ.snoc B) r' C}
    (h : ValidAt pe (.case (opDerivation htrg arg.derivation) dl dr)
      (.case (opDerivation htrg arg.derivation) dl' dr')) :
    (∀ ρ : BoundEnv (CVal α Φ) Δ, ∀ v : CVal α Φ A, ∃ ch : Choice α Φ,
      mrun (choiceModel pe ch) dl (ρ.snoc v) = mrun (choiceModel pe ch) dl' (ρ.snoc v)) ∧
    (∀ ρ : BoundEnv (CVal α Φ) Δ, ∀ v : CVal α Φ B, ∃ ch : Choice α Φ,
      mrun (choiceModel pe ch) dr (ρ.snoc v) = mrun (choiceModel pe ch) dr' (ρ.snoc v)) := by
  have hnot : ¬ ProdTy (instrTrg (τ := Ty α) f) := fun h => by rw [htrg] at h; exact h
  have run := fun (val : CVal α Φ (instrTrg (τ := Ty α) f)) (ρ : BoundEnv (CVal α Φ) Δ) =>
    mrun_of_validAt (M := choiceModel pe (pinChoice leftChoice f
        (encode ((Free.ofSymbol (Φ := Φ) (pe := pe) arg).eval ρ)) val))
      (choice_pure (fun g hg _ => pinChoice_total (leftChoice_total hps) _ _ _ g hg)) h ρ
  have pinned := fun (val : CVal α Φ (instrTrg (τ := Ty α) f)) (ρ : BoundEnv (CVal α Φ) Δ) =>
    eval_choice_sum (pe := pe) hf hnot ((Free.ofSymbol (Φ := Φ) (pe := pe) arg).eval ρ)
      (pinChoice_self leftChoice f _ val)
  refine ⟨fun ρ v => ⟨pinChoice leftChoice f
      (encode ((Free.ofSymbol (Φ := Φ) (pe := pe) arg).eval ρ))
      (cast (congrArg (CVal α Φ) htrg.symm) (Sum.inl v)), ?_⟩,
    fun ρ v => ⟨pinChoice leftChoice f
      (encode ((Free.ofSymbol (Φ := Φ) (pe := pe) arg).eval ρ))
      (cast (congrArg (CVal α Φ) htrg.symm) (Sum.inr v)), ?_⟩⟩
  · have := run (cast (congrArg (CVal α Φ) htrg.symm) (Sum.inl v)) ρ
    rwa [mrun_query_inl htrg arg dl dr ρ (pinned _ ρ),
      mrun_query_inl htrg arg dl' dr' ρ (pinned _ ρ)] at this
  · have := run (cast (congrArg (CVal α Φ) htrg.symm) (Sum.inr v)) ρ
    rwa [mrun_query_inr htrg arg dl dr ρ (pinned _ ρ),
      mrun_query_inr htrg arg dl' dr' ρ (pinned _ ρ)] at this

/-- Product-calling branches equal in every choice model at every payload
are natively equal at `pe`. -/
theorem branch_reflect {m : Nat} {Γ : BoundCtx (Ty α) m} {t u : Tm Empty Φ m} {D : Ty α}
    (d : Derivation Φ Γ₀ Γ t D) (e : Derivation Φ Γ₀ Γ u D)
    (ht : ProdCalls (α := α) pe t) (hu : ProdCalls (α := α) pe u)
    (h : ∀ ρ : BoundEnv (CVal α Φ) Γ, ∃ ch : Choice α Φ,
      mrun (choiceModel pe ch) d ρ = mrun (choiceModel pe ch) e ρ) :
    AbortEquiv pe Γ₀ Γ t u D := by
  let : HasEff Φ RTag := restrictEff (α := α) pe
  have hres := ProdCallsProofs.restrict_isPure (α := α) (Φ := Φ) (pe := pe)
  refine ProdCallsProofs.abortEquiv_mono (p₁ := RTag.pure) (fun g hg => ((hres g).mp hg).1)
    (MixedProofs.abortEquiv_of_crun_general (fun g hg => ((hres g).mp hg).2) d e (fun ρ => ?_))
  obtain ⟨ch, hch⟩ := h ρ
  rwa [mrun_choice (ch := ch) hres d ht, mrun_choice (ch := ch) hres e hu] at hch

/-- **Payload-aware sum reflection.** A case on one fixed-key declared-pure
sum query, with product-calling branches over arbitrary payload types, is
valid only if it is natively equal. -/
theorem sumCase_reflect (hps : PureSum (α := α) (Φ := Φ) pe) (hf : IsPure pe f)
    (htrg : instrTrg (τ := Ty α) f = .coprod A B) (arg : Symbol Δ (instrSrc (τ := Ty α) f))
    (dl : Derivation Φ Γ₀ (Δ.snoc A) l C) (dl' : Derivation Φ Γ₀ (Δ.snoc A) l' C)
    (dr : Derivation Φ Γ₀ (Δ.snoc B) r C) (dr' : Derivation Φ Γ₀ (Δ.snoc B) r' C)
    (hl : ProdCalls (α := α) pe l) (hl' : ProdCalls (α := α) pe l')
    (hr : ProdCalls (α := α) pe r) (hr' : ProdCalls (α := α) pe r')
    (h : ValidAt pe (.case (opDerivation htrg arg.derivation) dl dr)
      (.case (opDerivation htrg arg.derivation) dl' dr')) :
    AbortEquiv pe Γ₀ Δ (.case (.op f arg.term) l r) (.case (.op f arg.term) l' r') C := by
  obtain ⟨left, right⟩ := branches_of_validAt hps hf htrg arg h
  refine Refinement.case (Refinement.refl (opDerivation htrg arg.derivation).toHasType)
    (branch_reflect dl dl' hl hl' (fun ρ => ?_)) (branch_reflect dr dr' hr hr' (fun ρ => ?_))
  · rw [env_snoc_eta ρ]
    exact left _ _
  · rw [env_snoc_eta ρ]
    exact right _ _

/-- Completeness for one fixed-key declared-pure sum query. -/
theorem sumCase_iff (hps : PureSum (α := α) (Φ := Φ) pe) (hf : IsPure pe f)
    (htrg : instrTrg (τ := Ty α) f = .coprod A B) (arg : Symbol Δ (instrSrc (τ := Ty α) f))
    (dl : Derivation Φ Γ₀ (Δ.snoc A) l C) (dl' : Derivation Φ Γ₀ (Δ.snoc A) l' C)
    (dr : Derivation Φ Γ₀ (Δ.snoc B) r C) (dr' : Derivation Φ Γ₀ (Δ.snoc B) r' C)
    (hl : ProdCalls (α := α) pe l) (hl' : ProdCalls (α := α) pe l')
    (hr : ProdCalls (α := α) pe r) (hr' : ProdCalls (α := α) pe r') :
    AbortEquiv pe Γ₀ Δ (.case (.op f arg.term) l r) (.case (.op f arg.term) l' r') C ↔
      ValidAt pe (.case (opDerivation htrg arg.derivation) dl dr)
        (.case (opDerivation htrg arg.derivation) dl' dr') :=
  ⟨fun h => validAt_of_abortEquiv _ _ h,
    sumCase_reflect hps hf htrg arg dl dl' dr dr' hl hl' hr hr'⟩

/-- A let-bound query continues at its answer. -/
theorem mrun_query_let {T D : Ty α} {k : Tm Empty Φ (n + 1)}
    (htrg : instrTrg (τ := Ty α) f = T) (arg : Symbol Δ (instrSrc (τ := Ty α) f))
    (dk : Derivation Φ Γ₀ (Δ.snoc T) k D) (ρ : BoundEnv (CVal α Φ) Δ) {w : CVal α Φ T}
    (hv : M.eval f ((Free.ofSymbol (Φ := Φ) (pe := pe) arg).eval ρ) =
      pure (cast (congrArg (CVal α Φ) htrg.symm) w)) :
    mrun M (.let₁ (opDerivation htrg arg.derivation) dk) ρ = mrun M dk (ρ.snoc w) := by
  have hx := mrun_opDerivation htrg _ ρ (mrun_symbol (pe := pe) arg ρ) hv
  simp only [mrun, LocallyNameless.Derivation.denote] at hx ⊢
  rw [hx, pure_bind]

/-- **Let-bound query extensionality.** Product-calling continuations of one
let-bound declared-pure query whose result is not product-generated (for
example `A + B`, with any payload types) are valid only if natively equal.
The continuation is reflected at the retained answer slot itself: a choice
model can pin the query to every value of its result type. -/
theorem letQuery_reflect {T D : Ty α} {k k' : Tm Empty Φ (n + 1)}
    (hps : PureSum (α := α) (Φ := Φ) pe) (hf : IsPure pe f)
    (htrg : instrTrg (τ := Ty α) f = T) (hT : ¬ ProdTy T)
    (arg : Symbol Δ (instrSrc (τ := Ty α) f))
    (dk : Derivation Φ Γ₀ (Δ.snoc T) k D) (dk' : Derivation Φ Γ₀ (Δ.snoc T) k' D)
    (hk : ProdCalls (α := α) pe k) (hk' : ProdCalls (α := α) pe k')
    (h : ValidAt pe (.let₁ (opDerivation htrg arg.derivation) dk)
      (.let₁ (opDerivation htrg arg.derivation) dk')) :
    AbortEquiv pe Γ₀ Δ (.let₁ (.op f arg.term) k) (.let₁ (.op f arg.term) k') D := by
  have hnot : ¬ ProdTy (instrTrg (τ := Ty α) f) := fun h => hT (htrg ▸ h)
  refine .let₁ (Refinement.refl (opDerivation htrg arg.derivation).toHasType)
    (branch_reflect dk dk' hk hk' (fun ρ => ?_))
  rw [env_snoc_eta ρ]
  let ρ₀ : BoundEnv (CVal α Φ) Δ := fun i => ρ i.succ
  let val := cast (congrArg (CVal α Φ) htrg.symm) (ρ 0)
  let ch := pinChoice leftChoice f (encode ((Free.ofSymbol (Φ := Φ) (pe := pe) arg).eval ρ₀)) val
  have pinned := eval_choice_sum (ch := ch) hf hnot
    ((Free.ofSymbol (Φ := Φ) (pe := pe) arg).eval ρ₀) (pinChoice_self leftChoice f _ val)
  have run := mrun_of_validAt (M := choiceModel pe ch)
    (choice_pure (fun g hg _ => pinChoice_total (leftChoice_total hps) _ _ _ g hg)) h ρ₀
  rw [mrun_query_let htrg arg dk ρ₀ pinned, mrun_query_let htrg arg dk' ρ₀ pinned] at run
  exact ⟨ch, run⟩

/-- Completeness for a let-bound declared-pure query with a result that is
not product-generated. -/
theorem letQuery_iff {T D : Ty α} {k k' : Tm Empty Φ (n + 1)}
    (hps : PureSum (α := α) (Φ := Φ) pe) (hf : IsPure pe f)
    (htrg : instrTrg (τ := Ty α) f = T) (hT : ¬ ProdTy T)
    (arg : Symbol Δ (instrSrc (τ := Ty α) f))
    (dk : Derivation Φ Γ₀ (Δ.snoc T) k D) (dk' : Derivation Φ Γ₀ (Δ.snoc T) k' D)
    (hk : ProdCalls (α := α) pe k) (hk' : ProdCalls (α := α) pe k') :
    AbortEquiv pe Γ₀ Δ (.let₁ (.op f arg.term) k) (.let₁ (.op f arg.term) k') D ↔
      ValidAt pe (.let₁ (opDerivation htrg arg.derivation) dk)
        (.let₁ (opDerivation htrg arg.derivation) dk') :=
  ⟨fun h => validAt_of_abortEquiv _ _ h, letQuery_reflect hps hf htrg hT arg dk dk' hk hk'⟩

end Reflect

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SumPayloadProofs
