module

public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Bind
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Mixed.Model

/-! # Requests with pure, product-calling arguments

A request argument may be any pure term that calls only product-valued pure
primitives (`Pure`, `ProdCalls`), in particular the term of a canonical
symbolic value `v : Free Φ pe Γ A` (constructors over variables and atom
projections of product-valued pure calls, `Free.app`). In a choice model
such a call is not consulted: it returns its application codes, as in the
code model, so the argument runs at once to a value (`mrun_free`,
`SpineAlignProofs.leaf_pure`) and the request is pending on that value
(`mrun_req`). Shape cancellation then holds for such arguments
(`shape_cancelT`, `shape_runsT`).

Separation of atom slots alone does not make `Free.eval` injective: a slot
may hold an application code, e.g. a slot `y` holding the code of `f(x)`
evaluates like `f(x)` itself. At an input environment, where every atom
slot holds a distinct `Code.input` generator (`input_env`), it is injective
(`free_eval_injective`, from `MixedProofs.eval_injective_of`).
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.FreeReqProofs

open LocallyNameless (AbortEquiv Derivation Equiv HasType Pure Refinement Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open MixedProofs (cpullEnv)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε}
set_option backward.isDefEq.respectTransparency false

theorem projTerm_prodCalls {T : Ty α} {a : α} (p : LeafPath T a) : {n : Nat} → {t : Tm Empty Φ n} →
    ProdCalls (α := α) pe t → ProdCalls (α := α) pe (projTerm p t) := by
  induction p with
  | here => intro _ _ h; exact h
  | fst p ih => intro _ _ h; exact ih ⟨h, trivial⟩
  | snd p ih => intro _ _ h; exact ih ⟨h, trivial⟩

/-- A canonical symbolic value calls only product-valued pure primitives. -/
theorem free_prodCalls {n : Nat} {Δ : BoundCtx (Ty α) n} {A : Ty α} (v : Free Φ pe Δ A) :
    ProdCalls (α := α) pe v.term := by
  induction v with
  | var => trivial
  | unit => trivial
  | pair a b ha hb => exact ⟨ha, hb⟩
  | inl a ha => exact ha
  | inr b hb => exact hb
  | app f hf prod a p x hx => exact projTerm_prodCalls p ⟨fun _ => prod, hx⟩

/-- **A canonical symbolic value runs purely in every choice model**, to its
evaluation: product-valued pure calls return their application codes. -/
theorem mrun_free (ch : Choice α Φ) {n : Nat} {Δ : BoundCtx (Ty α) n} {A : Ty α}
    (v : Free Φ pe Δ A) (ρ : BoundEnv (CVal α Φ) Δ) :
    mrun (choiceModel pe ch) v.derivation ρ = pure (v.eval ρ) := by
  classical
  have hag : ∀ f : Φ, (IsPure pe f → ProdTy (instrTrg (τ := Ty α) f)) →
      ∀ x, (choiceModel pe ch).eval f x = (codeModel pe).eval f x := by
    intro f hp x
    by_cases hf : IsPure pe f
    · simp only [choiceModel, codeModel, hf, hp hf, ite_true]
      rfl
    · simp only [choiceModel, codeModel, hf, ite_false]
  exact (SumPayloadProofs.mrun_congr hag v.derivation (free_prodCalls v) ρ).trans
    (PureAtomProofs.crun_free v ρ)

/-- A request on an argument that runs to a value is pending on that value. -/
theorem mrun_req {ch : Choice α Φ} {n : Nat} {Δ : BoundCtx (Ty α) n} {g : Φ} (hg : ¬ IsPure pe g)
    {a : Tm Empty Φ n} (da : Derivation Φ Γ₀ Δ a (instrSrc (τ := Ty α) g)) {k : Tm Empty Φ (n + 1)}
    {A : Ty α} (dk : Derivation Φ Γ₀ (Δ.snoc (instrTrg (τ := Ty α) g)) k A) (ρ : BoundEnv (CVal α Φ) Δ)
    {v : CVal α Φ (instrSrc (τ := Ty α) g)} (hv : mrun (choiceModel pe ch) da ρ = pure v) :
    mrun (choiceModel pe ch) (.let₁ (.op (f := g) da) dk) ρ =
      (pending g v >>= fun y => mrun (choiceModel pe ch) dk (ρ.snoc y)) := by
  change ((mrun _ da ρ >>= (choiceModel pe ch).eval g) >>= _) = _
  rw [hv]
  erw [pure_bind]
  rw [SumPayloadProofs.eval_choice_effectful hg]
  rfl

theorem request_congrT {n : Nat} {Δ : BoundCtx (Ty α) n} {g : Φ} {a : Tm Empty Φ n}
    (ha : HasType Φ Γ₀ Δ a (instrSrc (τ := Ty α) g)) {k l : Tm Empty Φ (n + 1)} {A : Ty α}
    (h : AbortEquiv pe Γ₀ (Δ.snoc (instrTrg (τ := Ty α) g)) k l A) :
    AbortEquiv pe Γ₀ Δ (.let₁ (.op g a) k) (.let₁ (.op g a) l) A :=
  .let₁ (Refinement.refl (.op ha)) h

/-- **Shape cancellation** for a pure, product-calling request argument. -/
theorem shape_cancelT {ch : Choice α Φ} (htot : ChoiceTotal pe ch) {n : Nat}
    {Δ : BoundCtx (Ty α) n} {g : Φ} (hg : ¬ IsPure pe g) {a : Tm Empty Φ n}
    (da : Derivation Φ Γ₀ Δ a (instrSrc (τ := Ty α) g)) (hp : Pure pe a) (hc : ProdCalls (α := α) pe a)
    {t u : Tm Empty Φ (n + 1)} {D : Ty α}
    (dt : Derivation Φ Γ₀ (Δ.snoc (instrTrg (τ := Ty α) g)) t D)
    (du : Derivation Φ Γ₀ (Δ.snoc (instrTrg (τ := Ty α) g)) u D)
    (s : Shape (instrTrg (τ := Ty α) g))
    (dot : Derivation Φ Γ₀ (s.extend Δ).2 (s.open Δ t) D)
    (dou : Derivation Φ Γ₀ (s.extend Δ).2 (s.open Δ u) D)
    (ρ : BoundEnv (CVal α Φ) (s.extend Δ).2) (sep : Separated ρ)
    (h : mrun (choiceModel pe ch) (.let₁ (.op (f := g) da) dt) (cpullEnv (s.weaken Δ) ρ) =
      mrun (choiceModel pe ch) (.let₁ (.op (f := g) da) du) (cpullEnv (s.weaken Δ) ρ)) :
    mrun (choiceModel pe ch) dot ρ = mrun (choiceModel pe ch) dou ρ := by
  obtain ⟨v, hv⟩ := SpineAlignProofs.leaf_pure (ch := ch) da hp hc (cpullEnv (s.weaken Δ) ρ)
  rw [mrun_req hg da dt _ hv, mrun_req hg da du _ hv] at h
  rw [ShapeReplyProofs.mrun_open_pull htot s dt dot ρ sep, ShapeReplyProofs.mrun_open_pull htot s du dou ρ sep]
  exact ReplyQueryProofs.pending_cancel h _

/-- Shape cancellation for a dispatch, read at one shape. -/
theorem shape_runsT {ch : Choice α Φ} (htot : ChoiceTotal pe ch) {n : Nat} {Γ : BoundCtx (Ty α) n}
    {g : Φ} (hg : ¬ IsPure pe g) {a : Tm Empty Φ n} (da : Derivation Φ Γ₀ Γ a (instrSrc (τ := Ty α) g))
    (hp : Pure pe a) (hc : ProdCalls (α := α) pe a) {D : Ty α}
    {k₁ k₂ : (s : Shape (instrTrg (τ := Ty α) g)) → Tm Empty Φ (s.extend Γ).1}
    (hk₁ : ∀ s, HasType Φ Γ₀ (s.extend Γ).2 (k₁ s) D) (hk₂ : ∀ s, HasType Φ Γ₀ (s.extend Γ).2 (k₂ s) D)
    (d₁ : Derivation Φ Γ₀ (Γ.snoc (instrTrg (τ := Ty α) g)) (Shape.disp _ Γ k₁) D)
    (d₂ : Derivation Φ Γ₀ (Γ.snoc (instrTrg (τ := Ty α) g)) (Shape.disp _ Γ k₂) D)
    (s : Shape (instrTrg (τ := Ty α) g)) {x₁ x₂ : Tm Empty Φ (s.extend Γ).1}
    (e₁ : Derivation Φ Γ₀ (s.extend Γ).2 x₁ D) (e₂ : Derivation Φ Γ₀ (s.extend Γ).2 x₂ D)
    (hx₁ : k₁ s = x₁) (hx₂ : k₂ s = x₂) (ρ : BoundEnv (CVal α Φ) (s.extend Γ).2) (sep : Separated ρ)
    (h : mrun (choiceModel pe ch) (.let₁ (.op (f := g) da) d₁) (cpullEnv (s.weaken Γ) ρ) =
      mrun (choiceModel pe ch) (.let₁ (.op (f := g) da) d₂) (cpullEnv (s.weaken Γ) ρ)) :
    mrun (choiceModel pe ch) e₁ ρ = mrun (choiceModel pe ch) e₂ ρ := by
  subst hx₁ hx₂
  let o₁ : Derivation Φ Γ₀ _ (s.open Γ (Shape.disp _ Γ k₁)) D :=
    Classical.choice (Derivation.ofHasType (s.open_typed d₁.toHasType))
  let o₂ : Derivation Φ Γ₀ _ (s.open Γ (Shape.disp _ Γ k₂)) D :=
    Classical.choice (Derivation.ofHasType (s.open_typed d₂.toHasType))
  have mid := shape_cancelT htot hg da hp hc d₁ d₂ s o₁ o₂ ρ sep h
  exact (ReplyQueryProofs.choiceRuns_of_abortEquiv e₁ o₁
      (.equiv (ShapeDispProofs.disp_reify _ hk₁ s).symm) ch htot ρ sep).trans
    (mid.trans (ReplyQueryProofs.choiceRuns_of_abortEquiv o₂ e₂
      (.equiv (ShapeDispProofs.disp_reify _ hk₂ s)) ch htot ρ sep))

/-- Every atom slot holds an input generator. -/
abbrev Inputs {n : Nat} {Γ : BoundCtx (Ty α) n} (ρ : BoundEnv (CVal α Φ) Γ) : Prop :=
  MixedProofs.InputEnv ρ

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
/-- **An input environment**: every atom slot holds its own input generator,
unless some slot type is empty. -/
theorem input_env {n : Nat} (Γ : BoundCtx (Ty α) n) :
    (∃ ρ : BoundEnv (CVal α Φ) Γ, Separated ρ ∧ Inputs ρ) ∨ (∀ _ : BoundEnv (CVal α Φ) Γ, False) := by
  classical
  by_cases h : ∀ i, Nonempty (CVal α Φ (Γ.get i))
  · left
    let ρ : BoundEnv (CVal α Φ) Γ := fun i =>
      if hb : ∃ a, Γ.get i = .base a then
        cast (congrArg (CVal α Φ) hb.choose_spec).symm (Code.input i.val : Code Φ)
      else (h i).some
    have slot : ∀ i a (hi : Γ.get i = .base a),
        (cast (congrArg (CVal α Φ) hi) (ρ i) : Code Φ) = Code.input i.val := by
      intro i a hi
      have hb : ∃ a, Γ.get i = .base a := ⟨a, hi⟩
      simp [ρ, hb]
    refine ⟨ρ, fun i j a b hi hj heq => ?_, fun i a hi => ⟨i.val, slot i a hi⟩⟩
    rw [slot i a hi, slot j b hj] at heq
    exact Fin.ext (Code.input.inj heq)
  · right
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact fun ρ => hi ⟨ρ i⟩

/-- **Injectivity of canonical symbolic values at an input environment.** -/
theorem free_eval_injective {n : Nat} {Δ : BoundCtx (Ty α) n} {ρ : BoundEnv (CVal α Φ) Δ}
    (sep : Separated ρ) (inp : Inputs ρ) {A : Ty α} :
    Function.Injective (Free.eval (pe := pe) ρ : Free Φ pe Δ A → CVal α Φ A) := by
  intro v
  induction v with
  | var i a h =>
    intro w hw
    cases w with
    | var j _ h' =>
      obtain rfl := sep i j a a h h' hw
      rfl
    | app f hf _ _ q x =>
      obtain ⟨k, hk⟩ := inp i a h
      have hc : (Code.input k : Code Φ) = Code.app f (pathTag q (encode (x.eval ρ))) :=
        hk.symm.trans hw
      cases hc
  | unit => intro w _; cases w; rfl
  | pair a b iha ihb =>
    intro w hw
    cases w with
    | pair c d =>
      obtain ⟨h1, h2⟩ := Prod.mk.inj hw
      rw [iha h1, ihb h2]
  | inl a ih =>
    intro w hw
    cases w with
    | inl c => rw [ih (Sum.inl.inj hw)]
    | inr _ => cases hw
  | inr b ih =>
    intro w hw
    cases w with
    | inl _ => cases hw
    | inr d => rw [ih (Sum.inr.inj hw)]
  | app f hf _ a p x ih =>
    intro w hw
    cases w with
    | var j _ h' =>
      obtain ⟨k, hk⟩ := inp j a h'
      have hc : Code.app f (pathTag p (encode (x.eval ρ))) = (Code.input k : Code Φ) :=
        hw.trans hk
      cases hc
    | app g hg _ _ q y =>
      have hc : Code.app f (pathTag p (encode (x.eval ρ))) =
          Code.app g (pathTag q (encode (y.eval ρ))) := hw
      obtain ⟨rfl, hxy⟩ := Code.app.inj hc
      obtain ⟨rfl, hcode⟩ := PureAtomProofs.pathTag_inj p q hxy
      cases ih (PureAtomProofs.encode_injective _ _ hcode)
      rfl

/-- **Branch reflection at input environments.** Two product-calling bodies
whose runs agree in some choice at every separated input environment are
natively equivalent: such runs do not consult the choice, and code-model
reflection needs only canonical input environments
(`MixedProofs.abortEquiv_of_crun_inputs`). -/
theorem branch_reflect_inputs {m : Nat} {Γ : BoundCtx (Ty α) m} {t u : Tm Empty Φ m} {D : Ty α}
    (d : Derivation Φ Γ₀ Γ t D) (e : Derivation Φ Γ₀ Γ u D)
    (ht : ProdCalls (α := α) pe t) (hu : ProdCalls (α := α) pe u)
    (h : ∀ ρ : BoundEnv (CVal α Φ) Γ, Separated ρ → Inputs ρ → ∃ ch : Choice α Φ,
      mrun (choiceModel pe ch) d ρ = mrun (choiceModel pe ch) e ρ) :
    AbortEquiv pe Γ₀ Γ t u D := by
  let : HasEff Φ RTag := restrictEff (α := α) pe
  have hres := ProdCallsProofs.restrict_isPure (α := α) (Φ := Φ) (pe := pe)
  refine ProdCallsProofs.abortEquiv_mono (p₁ := RTag.pure) (fun g hg => ((hres g).mp hg).1)
    (MixedProofs.abortEquiv_of_crun_inputs (fun g hg => ((hres g).mp hg).2) d e (fun ρ hρ hin => ?_))
  obtain ⟨ch, hch⟩ := h ρ hρ hin
  rwa [SumPayloadProofs.mrun_choice (ch := ch) hres d ht,
    SumPayloadProofs.mrun_choice (ch := ch) hres e hu] at hch

/-- Evaluating a renamed symbolic value reads the environment back. -/
theorem free_eval_rename {n m : Nat} {Δ : BoundCtx (Ty α) n} {Δ' : BoundCtx (Ty α) m}
    (W : BoundCtx.Renaming Δ Δ') {A : Ty α} (v : Free Φ pe Δ A) (ρ : BoundEnv (CVal α Φ) Δ') :
    (v.rename W).eval ρ = v.eval (cpullEnv W ρ) := by
  induction v with
  | var i a h =>
    change cast _ (ρ (W.toFun i)) = cast _ (cast _ (ρ (W.toFun i)))
    rw [cast_cast]
  | unit => rfl
  | pair a b ha hb =>
    change ((a.rename W).eval ρ, (b.rename W).eval ρ) = (a.eval _, b.eval _)
    rw [ha, hb]
  | inl a ha =>
    change Sum.inl ((a.rename W).eval ρ) = Sum.inl (a.eval _)
    rw [ha]
  | inr b hb =>
    change Sum.inr ((b.rename W).eval ρ) = Sum.inr (b.eval _)
    rw [hb]
  | app f hf prod a p x hx =>
    change Code.app f (pathTag p (encode ((x.rename W).eval ρ))) = Code.app f (pathTag p (encode (x.eval _)))
    rw [hx]

section Keys

/-- A pure call on a canonical symbolic argument: a dispatch key. -/
structure FQuery (Φ : Type) [HasTy Φ (Ty α)] [HasEff Φ ε] (pe : ε) {n : Nat}
    (Δ : BoundCtx (Ty α) n) where
  op : Φ
  arg : Free Φ pe Δ (instrSrc (τ := Ty α) op)

/-- A key read over a renamed context. -/
@[expose] def FQuery.rename {n m : Nat} {Δ : BoundCtx (Ty α) n} {Δ' : BoundCtx (Ty α) m}
    (W : BoundCtx.Renaming Δ Δ') (q : FQuery Φ pe Δ) : FQuery Φ pe Δ' :=
  ⟨q.op, q.arg.rename W⟩

/-- The call of a key. -/
@[expose] def fkey {n : Nat} {Δ : BoundCtx (Ty α) n} (k : FQuery Φ pe Δ) : Tm Empty Φ n :=
  .op k.op k.arg.term

/-- Known keys and values, read over a renamed context. -/
@[expose] def liftF {n m : Nat} {Γ : BoundCtx (Ty α) n} {Γ' : BoundCtx (Ty α) m}
    (W : BoundCtx.Renaming Γ Γ') (Kn : List (FQuery Φ pe Γ × Tm Empty Φ n)) :
    List (FQuery Φ pe Γ' × Tm Empty Φ m) :=
  Kn.map fun p => (p.1.rename W, p.2.rename W.toFun)

theorem fkey_rename {n m : Nat} {Δ : BoundCtx (Ty α) n} {Δ' : BoundCtx (Ty α) m}
    (W : BoundCtx.Renaming Δ Δ') (k : FQuery Φ pe Δ) :
    (fkey k).rename W.toFun = fkey (k.rename W) := by
  change Tm.op k.op (k.arg.term.rename _) = Tm.op k.op (k.arg.rename _).term
  rw [MixedProofs.Free.rename_term]

/-- **Distinct keys have distinct codes at an input environment.** -/
theorem fquery_eq_of_key {n : Nat} {Δ : BoundCtx (Ty α) n} {ρ : BoundEnv (CVal α Φ) Δ}
    (sep : Separated ρ) (inp : Inputs ρ) (q₁ q₂ : FQuery Φ pe Δ) (hop : q₁.op = q₂.op)
    (hc : encode (q₁.arg.eval ρ) = encode (q₂.arg.eval ρ)) : q₁ = q₂ := by
  obtain ⟨f, a⟩ := q₁
  obtain ⟨g, b⟩ := q₂
  change f = g at hop
  subst hop
  change encode (a.eval ρ) = encode (b.eval ρ) at hc
  rw [free_eval_injective sep inp (PureAtomProofs.encode_injective _ _ hc)]

theorem mrun_query_inlF {ch : Choice α Φ} {n : Nat} {Δ : BoundCtx (Ty α) n} {f : Φ} {A B C : Ty α}
    {l r : Tm Empty Φ (n + 1)} (htrg : instrTrg (τ := Ty α) f = .coprod A B)
    (arg : Free Φ pe Δ (instrSrc (τ := Ty α) f))
    (dl : Derivation Φ Γ₀ (Δ.snoc A) l C) (dr : Derivation Φ Γ₀ (Δ.snoc B) r C)
    (ρ : BoundEnv (CVal α Φ) Δ) {v : CVal α Φ A}
    (hv : (choiceModel pe ch).eval f (arg.eval ρ) = pure (cast (congrArg (CVal α Φ) htrg.symm) (Sum.inl v))) :
    mrun (choiceModel pe ch) (.case (opDerivation htrg arg.derivation) dl dr) ρ =
      mrun (choiceModel pe ch) dl (ρ.snoc v) :=
  SumPayloadProofs.mrun_case_inl dl dr (SumPayloadProofs.mrun_opDerivation htrg _ ρ (mrun_free ch arg ρ) hv)

theorem mrun_query_inrF {ch : Choice α Φ} {n : Nat} {Δ : BoundCtx (Ty α) n} {f : Φ} {A B C : Ty α}
    {l r : Tm Empty Φ (n + 1)} (htrg : instrTrg (τ := Ty α) f = .coprod A B)
    (arg : Free Φ pe Δ (instrSrc (τ := Ty α) f))
    (dl : Derivation Φ Γ₀ (Δ.snoc A) l C) (dr : Derivation Φ Γ₀ (Δ.snoc B) r C)
    (ρ : BoundEnv (CVal α Φ) Δ) {v : CVal α Φ B}
    (hv : (choiceModel pe ch).eval f (arg.eval ρ) = pure (cast (congrArg (CVal α Φ) htrg.symm) (Sum.inr v))) :
    mrun (choiceModel pe ch) (.case (opDerivation htrg arg.derivation) dl dr) ρ =
      mrun (choiceModel pe ch) dr (ρ.snoc v) :=
  SumPayloadProofs.mrun_case_inr dl dr (SumPayloadProofs.mrun_opDerivation htrg _ ρ (mrun_free ch arg ρ) hv)

theorem op_typed {n : Nat} {Γ : BoundCtx (Ty α) n} {f : Φ} {a : Tm Empty Φ n} {A B : Ty α}
    (htrg : instrTrg (τ := Ty α) f = .coprod A B) (ha : HasType Φ Γ₀ Γ a (instrSrc (τ := Ty α) f)) :
    HasType Φ Γ₀ Γ (.op f a) (.coprod A B) := by
  have h := HasType.op (Φ := Φ) (Γ := Γ₀) (β := Γ) (f := f) ha
  rw [htrg] at h
  exact h

/-- Sum eta on a call with any typed argument. -/
theorem sum_etaT {n : Nat} {Γ : BoundCtx (Ty α) n} (g : Φ) {a : Tm Empty Φ n}
    (ha : HasType Φ Γ₀ Γ a (instrSrc (τ := Ty α) g))
    {A B : Ty α} (htrg : instrTrg (τ := Ty α) g = .coprod A B) {T : Tm Empty Φ (n + 1)} {D : Ty α}
    (hT : HasType Φ Γ₀ (Γ.snoc (instrTrg (τ := Ty α) g)) T D) :
    Equiv pe Γ₀ Γ (.let₁ (.op g a) T)
      (.case (.op g a) (T.bsubst (ClosureProofs.inlSub n)) (T.bsubst (ClosureProofs.inrSub n))) D := by
  have ho : HasType Φ Γ₀ Γ (.op g a) (.coprod A B) := by
    have h := HasType.op (Φ := Φ) (Γ := Γ₀) (β := Γ) (f := g) ha
    rw [htrg] at h
    exact h
  rw [htrg] at hT
  have hl : HasType Φ Γ₀ (Γ.snoc A) (.inl (.bv 0)) (.coprod A B) := .inl .bv
  have hr : HasType Φ Γ₀ (Γ.snoc B) (.inr (.bv 0)) (.coprod A B) := .inr .bv
  have bl : Tm.instantiate (Tm.underBinder T) (.inl (.bv 0)) = T.bsubst (ClosureProofs.inlSub n) := by
    unfold Tm.instantiate Tm.underBinder
    rw [Tm.bsubst_rename]
    exact Tm.bsubst_congr (fun i => Fin.cases rfl (fun _ => rfl) i) T
  have br : Tm.instantiate (Tm.underBinder T) (.inr (.bv 0)) = T.bsubst (ClosureProofs.inrSub n) := by
    unfold Tm.instantiate Tm.underBinder
    rw [Tm.bsubst_rename]
    exact Tm.bsubst_congr (fun i => Fin.cases rfl (fun _ => rfl) i) T
  rw [← bl, ← br]
  exact ((Equiv.let₁ (Equiv.caseEta ho).symm (.refl hT)).trans (Equiv.bindLetCase ho hl hr hT)).trans
    (Equiv.case (.refl ho) (Equiv.letBeta (.inl .bv) hl hT.underBinder)
      (Equiv.letBeta (.inr .bv) hr hT.underBinder))

end Keys

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.FreeReqProofs
