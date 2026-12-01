module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.Pure.Thms
public import Silmaril.SSA.Isotope.LetIter.Categorical.AbortSequence.Thms
public import Silmaril.SSA.Isotope.LetIter.Categorical.Kleisli.Thms
public import Silmaril.Semantics.NondeterministicTrace.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Substitution
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Split

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PureAtomProofs

open CategoryTheory
open LocallyNameless (AbortEquiv Derivation Equiv HasType Pure TypedSubst Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open LetIter.Semantics.Categorical

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε}
set_option backward.isDefEq.respectTransparency false

section Syntax

variable {n : Nat} {Δ : BoundCtx (Ty α) n}

theorem free_typed {A : Ty α} (v : Free Φ pe Δ A) : HasType Φ Γ₀ Δ v.term A :=
  v.derivation.toHasType

theorem free_pure {A : Ty α} (v : Free Φ pe Δ A) : Pure pe v.term := by
  induction v with
  | var => exact .bv
  | unit => exact .unit
  | pair _ _ iha ihb => exact .pair iha ihb
  | inl _ ih => exact .inl ih
  | inr _ ih => exact .inr ih
  | app _ hf _ _ p _ ih => exact SplitProofs.projTerm_pure p (.op hf ih)

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem term_cast {A B : Ty α} [HasTy Φ (Ty α)] [HasEff Φ ε] (h : A = B) (v : Free Φ pe Δ A) :
    (h ▸ v).term = v.term := by
  subst h
  rfl

theorem Free.eq_pair {A B : Ty α} (v : Free Φ pe Δ (.product A B)) :
    v = .pair v.unpair.1 v.unpair.2 := by
  cases v
  rfl

theorem Free.coprod_cases {A B : Ty α} (v : Free Φ pe Δ (.coprod A B)) :
    (∃ a, v = .inl a) ∨ (∃ b, v = .inr b) := by
  cases v with
  | inl a => exact .inl ⟨a, rfl⟩
  | inr b => exact .inr ⟨b, rfl⟩

/-- A symbolic value for every slot of `β`, over `Δ`. -/
abbrev FAssign (Φ : Type) [HasTy Φ (Ty α)] [HasEff Φ ε] (pe : ε) {m : Nat}
    (β : BoundCtx (Ty α) m) (Δ : BoundCtx (Ty α) n) :=
  (i : Fin m) → Free Φ pe Δ (β.get i)

@[expose] def FAssign.terms {m : Nat} {β : BoundCtx (Ty α) m} (σ : FAssign Φ pe β Δ) :
    Fin m → Tm Empty Φ n :=
  fun i => (σ i).term

@[expose] def FAssign.snoc {m : Nat} {β : BoundCtx (Ty α) m} {A : Ty α} (σ : FAssign Φ pe β Δ)
    (v : Free Φ pe Δ A) : FAssign Φ pe (β.snoc A) Δ :=
  Fin.cases v σ

theorem fassign_typed {m : Nat} {β : BoundCtx (Ty α) m} (σ : FAssign Φ pe β Δ) :
    TypedSubst (Γ := Γ₀) β Δ σ.terms :=
  fun i => free_typed (σ i)

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem FAssign.instantiate [HasTy Φ (Ty α)] [HasEff Φ ε] {m : Nat} {β : BoundCtx (Ty α) m}
    {A : Ty α} (σ : FAssign Φ pe β Δ) (v : Free Φ pe Δ A) (k : Tm Empty Φ (m + 1)) :
    Tm.instantiate (k.bsubst (Tm.upSub σ.terms)) v.term = k.bsubst (σ.snoc v).terms := by
  rw [instantiate_up]
  exact Tm.bsubst_congr (Fin.cases rfl (fun _ => rfl)) k

theorem pure_op_inv {f : Φ} {a : Tm Empty Φ n} (h : Pure pe (.op f a)) :
    IsPure pe f ∧ Pure pe a := by
  cases h with
  | op hf ha => exact ⟨hf, ha⟩

theorem pure_let₁_inv {a : Tm Empty Φ n} {b : Tm Empty Φ (n + 1)} (h : Pure pe (.let₁ a b)) :
    Pure pe a ∧ Pure pe b := by
  cases h with
  | let₁ ha hb => exact ⟨ha, hb⟩

theorem pure_pair_inv {a b : Tm Empty Φ n} (h : Pure pe (.pair a b)) : Pure pe a ∧ Pure pe b := by
  cases h with
  | pair ha hb => exact ⟨ha, hb⟩

theorem pure_let₂_inv {a : Tm Empty Φ n} {c : Tm Empty Φ (n + 2)} (h : Pure pe (.let₂ a c)) :
    Pure pe a ∧ Pure pe c := by
  cases h with
  | let₂ ha hc => exact ⟨ha, hc⟩

theorem pure_inl_inv {a : Tm Empty Φ n} (h : Pure pe (.inl a)) : Pure pe a := by
  cases h with
  | inl ha => exact ha

theorem pure_inr_inv {a : Tm Empty Φ n} (h : Pure pe (.inr a)) : Pure pe a := by
  cases h with
  | inr ha => exact ha

theorem pure_case_inv {e : Tm Empty Φ n} {l r : Tm Empty Φ (n + 1)} (h : Pure pe (.case e l r)) :
    Pure pe e ∧ Pure pe l ∧ Pure pe r := by
  cases h with
  | case he hl hr => exact ⟨he, hl, hr⟩

theorem pure_abort_inv {a : Tm Empty Φ n} (h : Pure pe (.abort a)) : Pure pe a := by
  cases h with
  | abort ha => exact ha

end Syntax

/-- Normalize a pure term under a symbolic assignment. Pure calls become
application nodes, and every structural redex is reduced. -/
noncomputable def nf (hpa : PureProduct (α := α) (Φ := Φ) pe) :
    {m : Nat} → {β : BoundCtx (Ty α) m} → {t : Tm Empty Φ m} → {A : Ty α} →
    Derivation Φ Γ₀ β t A → Pure pe t → {n : Nat} → {Δ : BoundCtx (Ty α) n} →
    FAssign Φ pe β Δ → Free Φ pe Δ A
  | _, _, _, _, .fv (x := x) _, _, _, _, _ => x.elim
  | _, _, _, _, .bv (ι := i), _, _, _, σ => σ i
  | _, _, _, _, .op (f := f) ha, hp, _, _, σ =>
    Free.call f (pure_op_inv hp).1 (hpa f (pure_op_inv hp).1) (nf hpa ha (pure_op_inv hp).2 σ)
  | _, _, _, _, .let₁ ha hb, hp, _, _, σ =>
    nf hpa hb (pure_let₁_inv hp).2 (σ.snoc (nf hpa ha (pure_let₁_inv hp).1 σ))
  | _, _, _, _, .unit, _, _, _, _ => .unit
  | _, _, _, _, .pair ha hb, hp, _, _, σ =>
    .pair (nf hpa ha (pure_pair_inv hp).1 σ) (nf hpa hb (pure_pair_inv hp).2 σ)
  | _, _, _, _, .let₂ ha hc, hp, _, _, σ =>
    nf hpa hc (pure_let₂_inv hp).2
      ((σ.snoc (nf hpa ha (pure_let₂_inv hp).1 σ).unpair.1).snoc
        (nf hpa ha (pure_let₂_inv hp).1 σ).unpair.2)
  | _, _, _, _, .inl ha, hp, _, _, σ => .inl (nf hpa ha (pure_inl_inv hp) σ)
  | _, _, _, _, .inr hb, hp, _, _, σ => .inr (nf hpa hb (pure_inr_inv hp) σ)
  | _, _, _, _, .case he hl hr, hp, _, _, σ =>
    (nf hpa he (pure_case_inv hp).1 σ).caseOn
      (fun a => nf hpa hl (pure_case_inv hp).2.1 (σ.snoc a))
      (fun b => nf hpa hr (pure_case_inv hp).2.2 (σ.snoc b))
  | _, _, _, _, .abort ha, hp, _, _, σ => (nf hpa ha (pure_abort_inv hp) σ).emptyElim

section Replay

variable {n : Nat} {Δ : BoundCtx (Ty α) n}

theorem replay_pair {m : Nat} {β : BoundCtx (Ty α) m} {A B D : Ty α}
    {k : Tm Empty Φ (m + 2)} (σ : FAssign Φ pe β Δ) (a : Free Φ pe Δ A) (b : Free Φ pe Δ B)
    (hk : HasType Φ Γ₀ ((β.snoc A).snoc B) k D) :
    Equiv pe Γ₀ Δ
      (.let₂ (.pair a.term b.term) (k.bsubst (Tm.upSub (Tm.upSub σ.terms))))
      (k.bsubst ((σ.snoc a).snoc b).terms) D := by
  have typed : HasType Φ Γ₀ ((Δ.snoc A).snoc B)
      (k.bsubst (Tm.upSub (Tm.upSub σ.terms))) D :=
    hk.bsubst (((fassign_typed σ).up A).up B)
  have left : HasType Φ Γ₀ Δ a.term A := free_typed a
  have right : HasType Φ Γ₀ Δ b.term B := free_typed b
  have inner := Equiv.letBeta (free_pure b).lift right.lift typed
  have outer := Equiv.letBeta (free_pure a) left inner.hasType.2
  have openBoth : Tm.instantiate (Tm.instantiate (k.bsubst (Tm.upSub (Tm.upSub σ.terms)))
      b.term.lift) a.term = k.bsubst ((σ.snoc a).snoc b).terms := by
    rw [instantiate_up, Tm.instantiate, Tm.bsubst_comp]
    apply Tm.bsubst_congr
    intro i
    refine Fin.cases ?_ (Fin.cases rfl (fun j => ?_)) i
    · simp only [Fin.cases_zero, Tm.lift, Tm.bsubst_rename]
      exact Tm.bsubst_id _
    · simp only [Fin.cases_succ, Tm.upSub_succ, Tm.lift, Tm.bsubst_rename]
      exact Tm.bsubst_id _
  rw [openBoth] at outer
  exact (Equiv.pairBeta left right typed).trans ((Equiv.let₁ (.refl left) inner).trans outer)

/-- Native replay: a pure term under a symbolic assignment equals its normal form. -/
theorem nf_equiv (hpa : PureProduct (α := α) (Φ := Φ) pe) {m : Nat} {β : BoundCtx (Ty α) m}
    {t : Tm Empty Φ m} {A : Ty α} (d : Derivation Φ Γ₀ β t A) :
    ∀ (hp : Pure pe t) {n : Nat} {Δ : BoundCtx (Ty α) n} (σ : FAssign Φ pe β Δ),
      Equiv pe Γ₀ Δ (t.bsubst σ.terms) (nf hpa d hp σ).term A := by
  induction d with
  | @fv _ _ x _ _ => exact x.elim
  | bv => intro _ _ _ σ; exact .refl (free_typed (σ _))
  | @op _ _ f a ha ih =>
    intro hp _ _ σ
    exact (Equiv.op (ih _ σ)).trans (SplitProofs.call_equiv f (pure_op_inv hp).1
      (hpa f (pure_op_inv hp).1) (nf hpa ha (pure_op_inv hp).2 σ) (free_pure _) (free_typed _))
  | @let₁ _ _ a b A B ha hb iha ihb =>
    intro hp _ Δ σ
    have typed : HasType Φ Γ₀ (Δ.snoc A) (b.bsubst (Tm.upSub σ.terms)) B :=
      hb.toHasType.bsubst ((fassign_typed σ).up A)
    have beta := Equiv.letBeta (free_pure (nf hpa ha (pure_let₁_inv hp).1 σ))
      (free_typed (nf hpa ha (pure_let₁_inv hp).1 σ)) typed
    rw [FAssign.instantiate] at beta
    exact (Equiv.let₁ (iha (pure_let₁_inv hp).1 σ) (.refl typed)).trans
      (beta.trans (ihb (pure_let₁_inv hp).2 _))
  | unit => intro _ _ _ _; exact .refl .unit
  | pair ha hb iha ihb =>
    intro hp _ _ σ
    exact .pair (iha (pure_pair_inv hp).1 σ) (ihb (pure_pair_inv hp).2 σ)
  | @let₂ _ _ a c A B C ha hc iha ihc =>
    intro hp _ Δ σ
    have typed : HasType Φ Γ₀ ((Δ.snoc A).snoc B) (c.bsubst (Tm.upSub (Tm.upSub σ.terms))) C :=
      hc.toHasType.bsubst (((fassign_typed σ).up A).up B)
    have hv := iha (pure_let₂_inv hp).1 σ
    rw [Free.eq_pair (nf hpa ha (pure_let₂_inv hp).1 σ)] at hv
    exact (Equiv.let₂ hv (.refl typed)).trans
      ((replay_pair σ _ _ hc.toHasType).trans (ihc (pure_let₂_inv hp).2 _))
  | inl ha ih => intro hp _ _ σ; exact .inl (ih (pure_inl_inv hp) σ)
  | inr hb ih => intro hp _ _ σ; exact .inr (ih (pure_inr_inv hp) σ)
  | @case _ _ e l r A B C he hl hr ihe ihl ihr =>
    intro hp _ Δ σ
    have tl : HasType Φ Γ₀ (Δ.snoc A) (l.bsubst (Tm.upSub σ.terms)) C :=
      hl.toHasType.bsubst ((fassign_typed σ).up A)
    have tr : HasType Φ Γ₀ (Δ.snoc B) (r.bsubst (Tm.upSub σ.terms)) C :=
      hr.toHasType.bsubst ((fassign_typed σ).up B)
    have he' := ihe (pure_case_inv hp).1 σ
    rcases Free.coprod_cases (nf hpa he (pure_case_inv hp).1 σ) with ⟨x, hx⟩ | ⟨y, hy⟩
    · rw [hx] at he'
      have unfolded :
          nf hpa (.case he hl hr) hp σ = nf hpa hl (pure_case_inv hp).2.1 (σ.snoc x) := by
        change Free.caseOn (nf hpa he (pure_case_inv hp).1 σ) _ _ = _
        rw [hx]
        rfl
      rw [unfolded]
      have beta := Equiv.letBeta (free_pure x) (free_typed x) tl
      rw [FAssign.instantiate] at beta
      exact (Equiv.case he' (.refl tl) (.refl tr)).trans
        ((Equiv.caseBetaL (free_typed x) tl tr).trans (beta.trans (ihl (pure_case_inv hp).2.1 _)))
    · rw [hy] at he'
      have unfolded :
          nf hpa (.case he hl hr) hp σ = nf hpa hr (pure_case_inv hp).2.2 (σ.snoc y) := by
        change Free.caseOn (nf hpa he (pure_case_inv hp).1 σ) _ _ = _
        rw [hy]
        rfl
      rw [unfolded]
      have beta := Equiv.letBeta (free_pure y) (free_typed y) tr
      rw [FAssign.instantiate] at beta
      exact (Equiv.case he' (.refl tl) (.refl tr)).trans
        ((Equiv.caseBetaR (free_typed y) tl tr).trans (beta.trans (ihr (pure_case_inv hp).2.2 _)))
  | abort ha ih => intro hp _ _ σ; exact (nf hpa ha (pure_abort_inv hp) σ).emptyElim

end Replay

section Normal

variable {n : Nat} {Δ : BoundCtx (Ty α) n}

/-- Each atom slot as an input variable. -/
noncomputable def idAssign (hΔ : Atomic Δ) : FAssign Φ pe Δ Δ :=
  fun i => (hΔ i).choose_spec.symm ▸ Free.var i (hΔ i).choose (hΔ i).choose_spec

theorem idAssign_terms (hΔ : Atomic Δ) : (idAssign (Φ := Φ) (pe := pe) hΔ).terms = fun i => .bv i :=
  funext fun _ => term_cast _ _

/-- Every pure term at an atomic context natively equals a symbolic value. -/
theorem normal_form (hpa : PureProduct (α := α) (Φ := Φ) pe) (hΔ : Atomic Δ) {t : Tm Empty Φ n}
    {A : Ty α} (d : Derivation Φ Γ₀ Δ t A) (hp : Pure pe t) :
    ∃ v : Free Φ pe Δ A, Equiv pe Γ₀ Δ t v.term A := by
  have h := nf_equiv hpa d hp (idAssign hΔ)
  rw [idAssign_terms, Tm.bsubst_id] at h
  exact ⟨_, h⟩

end Normal

section Semantics

variable {n : Nat} {Δ : BoundCtx (Ty α) n}

omit [HasTy Φ (Ty α)] in
theorem encode_injective [HasTy Φ (Ty α)] :
    {A : Ty α} → (x y : CVal α Φ A) → encode x = encode y → x = y
  | .base _, _, _, h => h
  | .product _ _, (a, b), (c, d), h => by
    simp only [encode, Code.pair.injEq] at h
    rw [encode_injective a c h.1, encode_injective b d h.2]
  | .unit, _, _, _ => rfl
  | .coprod _ _, .inl a, .inl c, h => by
    simp only [encode, Code.inl.injEq] at h
    rw [encode_injective a c h]
  | .coprod _ _, .inl _, .inr _, h => by simp [encode] at h
  | .coprod _ _, .inr _, .inl _, h => by simp [encode] at h
  | .coprod _ _, .inr b, .inr d, h => by
    simp only [encode, Code.inr.injEq] at h
    rw [encode_injective b d h]
  | .empty, z, _, _ => nomatch z

omit [HasTy Φ (Ty α)] in
theorem codeEnv_var (hΔ : Atomic Δ) (i : Fin n) {a : α} (h : Δ.get i = .base a) :
    cast (congrArg (CVal α Φ) h) (codeEnv hΔ i) = (Code.input i.val : Code Φ) := by
  unfold codeEnv
  rw [cast_cast]
  exact cast_eq _ _

omit [HasTy Φ (Ty α)] in
/-- Path tags are injective in the path and the tagged code. -/
theorem pathTag_inj {T : Ty α} {a : α} (p q : LeafPath T a) {c c' : Code Φ}
    (h : pathTag p c = pathTag q c') : p = q ∧ c = c' := by
  induction p with
  | here => cases q; exact ⟨rfl, h⟩
  | fst p ih =>
    cases q with
    | fst q => obtain ⟨rfl, e⟩ := ih q (Code.inl.inj h); exact ⟨rfl, e⟩
    | snd q => cases h
  | snd p ih =>
    cases q with
    | fst q => cases h
    | snd q => obtain ⟨rfl, e⟩ := ih q (Code.inr.inj h); exact ⟨rfl, e⟩

/-- At the canonical input environment, symbolic values are determined by
their codes. -/
theorem eval_injective (hΔ : Atomic Δ) {A : Ty α} :
    Function.Injective
      (Free.eval (pe := pe) (codeEnv (Φ := Φ) hΔ) : Free Φ pe Δ A → CVal α Φ A) := by
  intro v
  induction v with
  | var i a h =>
    intro w hw
    cases w with
    | var j _ h' =>
      have hc : (Code.input i.val : Code Φ) = Code.input j.val := by
        rw [← codeEnv_var hΔ i h, ← codeEnv_var hΔ j h']
        exact hw
      cases Fin.ext (Code.input.inj hc)
      rfl
    | app f hf _ _ q x =>
      have hc : (Code.input i.val : Code Φ) =
          Code.app f (pathTag q (encode (x.eval (codeEnv hΔ)))) := by
        rw [← codeEnv_var hΔ i h]
        exact hw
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
      have hc : Code.app f (pathTag p (encode (x.eval (codeEnv hΔ)))) =
          (Code.input j.val : Code Φ) := by
        rw [← codeEnv_var hΔ j h']
        exact hw
      cases hc
    | app g hg _ _ q y =>
      have hc : Code.app f (pathTag p (encode (x.eval (codeEnv hΔ)))) =
          Code.app g (pathTag q (encode (y.eval (codeEnv hΔ)))) := hw
      obtain ⟨rfl, hxy⟩ := Code.app.inj hc
      obtain ⟨rfl, hcode⟩ := pathTag_inj p q hxy
      cases ih (encode_injective _ _ hcode)
      rfl

/-- The atom of a value along a path. -/
@[expose] def projVal {T : Ty α} {a : α} : LeafPath T a → CVal α Φ T → Code Φ
  | .here _, v => v
  | .fst p, v => projVal p v.1
  | .snd p, v => projVal p v.2

omit [HasTy Φ (Ty α)] in
/-- A product-generated type has a value with any prescribed atom leaves. -/
theorem pureValue_some : (T : Ty α) → ProdTy T → (leaf : (a : α) → LeafPath T a → Code Φ) →
    ∃ V, pureValue T leaf = some V ∧ ∀ a (p : LeafPath T a), projVal p V = leaf a p
  | .base a, _, leaf => ⟨leaf a (.here a), rfl, fun _ p => by cases p; rfl⟩
  | .unit, _, _ => ⟨PUnit.unit, rfl, fun _ p => nomatch p⟩
  | .product A B, h, leaf => by
    obtain ⟨VA, hA, pA⟩ := pureValue_some A h.1 (fun a p => leaf a (.fst p))
    obtain ⟨VB, hB, pB⟩ := pureValue_some B h.2 (fun a p => leaf a (.snd p))
    refine ⟨(VA, VB), by simp [pureValue, hA, hB], fun a p => ?_⟩
    cases p with
    | fst p => exact pA a p
    | snd p => exact pB a p
  | .coprod _ _, h, _ => h.elim
  | .empty, h, _ => h.elim

/-- A declared-pure call answers with the value of its leaf codes. -/
theorem eval_pure_of {f : Φ} (hf : IsPure pe f) (x : CVal α Φ (instrSrc (τ := Ty α) f))
    {V : CVal α Φ (instrTrg (τ := Ty α) f)}
    (h : pureValue (instrTrg (τ := Ty α) f)
      (fun _ p => Code.app f (pathTag p (encode x))) = some V) :
    (codeModel pe).eval f x = pure V := by
  classical
  simp only [codeModel, hf, ite_true, h]

omit [HasTy Φ (Ty α)] in
private theorem pureValue_app_of_eq {T : Ty α} {a : α} (h : T = .base a) (f : Φ) (c : Code Φ) :
    pureValue T (fun _ p => Code.app f (pathTag p c)) =
      some (cast (congrArg (CVal α Φ) h.symm) (Code.app f c)) := by
  subst h
  rfl

/-- A declared-pure call with an atom result answers with its code at once. -/
theorem eval_pure {f : Φ} (hf : IsPure pe f) {a : α} (h : instrTrg (τ := Ty α) f = .base a)
    (x : CVal α Φ (instrSrc (τ := Ty α) f)) :
    (codeModel pe).eval f x = pure (cast (congrArg (CVal α Φ) h.symm) (Code.app f (encode x))) :=
  eval_pure_of hf x (pureValue_app_of_eq h f (encode x))

theorem eval_effectful {f : Φ} (hf : ¬ IsPure pe f) (x : CVal α Φ (instrSrc (τ := Ty α) f)) :
    (codeModel pe).eval f x = pending f x := by
  classical
  simp only [codeModel, hf, ite_false]

theorem crun_var (i : Fin n) {B : Ty α} (h : Δ.get i = B) (ρ : BoundEnv (CVal α Φ) Δ) :
    crun pe (varDerivation (Φ := Φ) i h) ρ = pure (cast (congrArg (CVal α Φ) h) (ρ i)) := by
  subst h
  rfl

/-- Projecting a pure run along a path runs to the projected atom. -/
theorem crun_proj {T : Ty α} {a : α} (p : LeafPath T a) {t : Tm Empty Φ n}
    (d : Derivation Φ Γ₀ Δ t T) (ρ : BoundEnv (CVal α Φ) Δ) {V : CVal α Φ T}
    (h : crun pe d ρ = pure V) : crun pe (projDerivation p d) ρ = pure (projVal p V) := by
  induction p generalizing t with
  | here => exact h
  | @fst A B b p ih =>
    apply ih
    change (crun pe d ρ >>= fun ab =>
      crun pe (varDerivation (Φ := Φ) (Δ := (Δ.snoc A).snoc B) 1 rfl)
        ((ρ.snoc ab.1).snoc ab.2)) = _
    rw [h, pure_bind]
    rfl
  | @snd A B b p ih =>
    apply ih
    change (crun pe d ρ >>= fun ab =>
      crun pe (varDerivation (Φ := Φ) (Δ := (Δ.snoc A).snoc B) 0 rfl)
        ((ρ.snoc ab.1).snoc ab.2)) = _
    rw [h, pure_bind]
    rfl

/-- Symbolic values run purely: declared-pure calls are neither pending nor logged. -/
theorem crun_free {A : Ty α} (v : Free Φ pe Δ A) (ρ : BoundEnv (CVal α Φ) Δ) :
    crun pe v.derivation ρ = pure (v.eval ρ) := by
  induction v with
  | var i _ h => exact crun_var i h ρ
  | unit => rfl
  | pair a b ha hb =>
    change (crun pe a.derivation ρ >>= fun x => crun pe b.derivation ρ >>= fun y => pure (x, y)) = _
    rw [ha, hb, pure_bind, pure_bind]
    rfl
  | inl a ih =>
    change (crun pe a.derivation ρ >>= fun x => pure (Sum.inl x)) = _
    rw [ih, pure_bind]
    rfl
  | inr a ih =>
    change (crun pe a.derivation ρ >>= fun x => pure (Sum.inr x)) = _
    rw [ih, pure_bind]
    rfl
  | app f hf prod a p x ih =>
    obtain ⟨V, hV, hproj⟩ := pureValue_some (instrTrg (τ := Ty α) f) prod
      (fun _ q => Code.app f (pathTag q (encode (x.eval ρ))))
    have hop : crun pe (.op (f := f) x.derivation) ρ = pure V := by
      change (crun pe x.derivation ρ >>= (codeModel pe).eval f) = _
      rw [ih, pure_bind, eval_pure_of hf _ hV]
    exact (crun_proj p _ ρ hop).trans (congrArg pure (hproj a p))

end Semantics

section Model

open Stop.Pure (ValidAt)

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

private theorem codeArrow_apply {n : Nat} {β : BoundCtx (Ty α) n} {t : Tm Empty Φ n} {A : Ty α}
    (d : Derivation Φ Γ₀ β t A) (ρ : boundObj (ofTypeModel (CVal α Φ)) β) :
    (denoteOfType (CVal α Φ) (codeModel (Φ := Φ) pe) (Morphism.CaseIter.derivation d)).of
      (PUnit.unit, ρ) = crun pe d (boundEnv (CVal α Φ) ρ) := by
  simp only [denoteOfType_eq, Morphism.CaseIter.denote_derivation, crun]
  congr 1
  funext x
  exact x.elim

/-- With declared-pure primitives returning atoms, the code model belongs to
the repaired class at purity test `pe`. -/
theorem crun_of_validAt (hpa : PureProduct (α := α) (Φ := Φ) pe) {n : Nat}
    {β : BoundCtx (Ty α) n} {t u : Tm Empty Φ n} {A : Ty α}
    {d : Derivation Φ Γ₀ β t A} {e : Derivation Φ Γ₀ β u A}
    (h : ValidAt pe d e) (ρ : BoundEnv (CVal α Φ) β) : crun pe d ρ = crun pe e ρ := by
  classical
  let := ofInstructionModel (CVal α Φ) (codeModel (Φ := Φ) pe)
  have arrows : denoteOfType (CVal α Φ) (codeModel (Φ := Φ) pe) (Morphism.CaseIter.derivation d) =
      denoteOfType (CVal α Φ) (codeModel (Φ := Φ) pe) (Morphism.CaseIter.derivation e) :=
    h (Kleisli.Adjunction.toKleisli (ofTypeMonad (CObs α Φ))) (ofTypeModel (CVal α Φ))
      (typingCoherent_ofType (ν := Empty) (fun _ : α => Code Φ) (codeModel (Φ := Φ) pe))
      (fun _ _ => ⟨rfl, rfl⟩)
      (fun f hf => by
        refine ⟨TypeCat.ofHom (fun x => (pureValue_some _ (hpa f hf)
          (fun _ p => Code.app f (pathTag p (encode x)))).choose), ?_⟩
        apply Kleisli.hom_ext
        apply ConcreteCategory.coe_ext
        funext x
        change (codeModel (Φ := Φ) pe).eval f x = pure _
        exact eval_pure_of hf x (pureValue_some _ (hpa f hf)
          (fun _ p => Code.app f (pathTag p (encode x)))).choose_spec.1)
  obtain ⟨packed, rfl⟩ := boundEnv_surjective β ρ
  rw [← codeArrow_apply, ← codeArrow_apply, arrows]

theorem crun_of_equiv (hpa : PureProduct (α := α) (Φ := Φ) pe) {n : Nat}
    {β : BoundCtx (Ty α) n} {t u : Tm Empty Φ n} {A : Ty α}
    (d : Derivation Φ Γ₀ β t A) (e : Derivation Φ Γ₀ β u A)
    (h : Equiv pe Γ₀ β t u A) (ρ : BoundEnv (CVal α Φ) β) : crun pe d ρ = crun pe e ρ :=
  crun_of_validAt hpa (Stop.Pure.validAt_of_abortEquiv d e (.equiv h)) ρ

end Model

section Reflection

open Stop.Pure (ValidAt validAt_of_abortEquiv)

variable {n : Nat} {Δ : BoundCtx (Ty α) n}

private theorem pure_inj {X : Type} {x y : X} (h : (pure x : CObs α Φ X) = pure y) : x = y := by
  have mem : ((Except.ok x : Except (CCall α Φ) X), (1 : FreeMonoid (CEvent α Φ))) ∈
      Tagged.outcomes (pure x : CObs α Φ X) := rfl
  rw [h] at mem
  exact Except.ok.inj (Prod.mk.inj mem).1

private theorem pending_inj {f : Φ} {x y : CVal α Φ (instrSrc (τ := Ty α) f)}
    (h : pending f x = pending f y) : x = y := by
  have mem : ((Except.error ⟨f, x⟩ : Except (CCall α Φ) _), (1 : FreeMonoid (CEvent α Φ))) ∈
      Tagged.outcomes (pending f x) := Set.mem_insert _ _
  rw [h] at mem
  rcases mem with hm | ⟨z, hz⟩
  · have hc := Except.error.inj (Prod.mk.inj hm).1
    exact eq_of_heq (CCall.mk.inj hc).2
  · cases (Prod.mk.inj hz).1

/-- Distinct symbolic values are separated by the repaired class. -/
theorem validAt_free_iff (hpa : PureProduct (α := α) (Φ := Φ) pe) (hΔ : Atomic Δ) {A : Ty α}
    (v w : Free Φ pe Δ A) : ValidAt pe v.derivation w.derivation ↔ v = w := by
  constructor
  · intro h
    have runs := crun_of_validAt hpa h (codeEnv hΔ)
    rw [crun_free, crun_free] at runs
    exact eval_injective hΔ (pure_inj runs)
  · rintro rfl
    exact validAt_of_abortEquiv _ _ (.equiv (.refl (free_typed v)))

/-- Completeness for pure terms at an atomic context, by the historic native
equations. -/
theorem equiv_of_validAt (hpa : PureProduct (α := α) (Φ := Φ) pe) (hΔ : Atomic Δ)
    {t u : Tm Empty Φ n} {A : Ty α} (d : Derivation Φ Γ₀ Δ t A) (e : Derivation Φ Γ₀ Δ u A)
    (ht : Pure pe t) (hu : Pure pe u) (h : ValidAt pe d e) : Equiv pe Γ₀ Δ t u A := by
  obtain ⟨v, hv⟩ := normal_form hpa hΔ d ht
  obtain ⟨w, hw⟩ := normal_form hpa hΔ e hu
  have runs := crun_of_validAt hpa h (codeEnv hΔ)
  rw [crun_of_equiv hpa d v.derivation hv, crun_of_equiv hpa e w.derivation hw,
    crun_free, crun_free] at runs
  cases eval_injective hΔ (pure_inj runs)
  exact hv.trans hw.symm

/-- An effectful request observes its pure argument: requests with valid-equal
calls have natively equal pure arguments. -/
theorem equiv_of_validAt_request (hpa : PureProduct (α := α) (Φ := Φ) pe) (hΔ : Atomic Δ)
    {g : Φ} (hg : ¬ IsPure pe g) {t u : Tm Empty Φ n}
    (dt : Derivation Φ Γ₀ Δ t (instrSrc (τ := Ty α) g))
    (du : Derivation Φ Γ₀ Δ u (instrSrc (τ := Ty α) g))
    (ht : Pure pe t) (hu : Pure pe u) (h : ValidAt pe (.op dt) (.op du)) :
    Equiv pe Γ₀ Δ t u (instrSrc (τ := Ty α) g) := by
  obtain ⟨v, hv⟩ := normal_form hpa hΔ dt ht
  obtain ⟨w, hw⟩ := normal_form hpa hΔ du hu
  have runs := crun_of_validAt hpa h (codeEnv hΔ)
  change (crun pe dt _ >>= (codeModel pe).eval g) = (crun pe du _ >>= (codeModel pe).eval g)
    at runs
  rw [crun_of_equiv hpa dt v.derivation hv, crun_of_equiv hpa du w.derivation hw,
    crun_free, crun_free, pure_bind, pure_bind, eval_effectful hg, eval_effectful hg] at runs
  cases eval_injective hΔ (pending_inj runs)
  exact hv.trans hw.symm

end Reflection

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PureAtomProofs
