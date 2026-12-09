module

public import Silmaril.SSA.Isotope.LetCase.Syntactic.EnvSubst.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Syntactic.Packing
public import Silmaril.SSA.Isotope.LetCase.AbortSequence.Thms

/-! # Proofs: typed pure environment substitution

The substitution algebra of `substAll` (composition with renaming, lifting,
bound substitution and itself), and the transport of purity, the core axioms,
exact equivalence, abort sequencing and directed refinement along a
`PureEnvSubst`.
-/

public section

namespace Silmaril.Isotope.LetCase.Syntactic.EnvSubstProofs

open Silmaril.Isotope.LetCase.LocallyNameless
  (HasType Tm Pure StructuralAxiom SequencingAxiom CoreAxiom Refinement TypedRelation
    AbortSequence AbortEquiv PureSubst)
open PackingProofs (substAll_ext rename_substAll bsubst_substAll substAll_hasType upSub_hasType)

local notation "Eqv" => Silmaril.Isotope.LetCase.LocallyNameless.Equiv

variable {τ Φ ε : Type} [TypeFormers τ] [HasTy Φ τ] [HasEff Φ ε] (pe : ε) {ν ν' ν'' : Type}

/-! ## Substitution algebra -/

/-- Substituting after a renaming substitutes the renamed bound environment. -/
theorem substAll_rename {n n' : Nat} (r : Fin n → Fin n') (t : Tm ν Φ n) :
    ∀ {m : Nat} (ρ : ν → Tm ν' Φ m) (σ : Fin n' → Tm ν' Φ m),
      substAll ρ σ (Tm.rename r t) = substAll ρ (fun i => σ (r i)) t := by
  induction t generalizing n' with
  | fv | bv | unit => intro _ _ _; rfl
  | op _ _ ih => intro _ ρ σ; simp only [Tm.rename_op, substAll, ih]
  | inl _ ih => intro _ ρ σ; simp only [Tm.rename_inl, substAll, ih]
  | inr _ ih => intro _ ρ σ; simp only [Tm.rename_inr, substAll, ih]
  | abort _ ih => intro _ ρ σ; simp only [Tm.rename_abort, substAll, ih]
  | pair _ _ iha ihb => intro _ ρ σ; simp only [Tm.rename_pair, substAll, iha, ihb]
  | let₁ a b iha ihb =>
      intro _ ρ σ
      simp only [Tm.rename_let₁, substAll, iha, ihb]
      congr 1
      exact substAll_ext (fun _ => rfl) (fun i => Fin.cases rfl (fun _ => rfl) i) b
  | let₂ a c iha ihc =>
      intro _ ρ σ
      simp only [Tm.rename_let₂, substAll, iha, ihc]
      congr 1
      exact substAll_ext (fun _ => rfl)
        (fun i => Fin.cases rfl (fun j => Fin.cases rfl (fun _ => rfl) j) i) c
  | case e l rr ihe ihl ihr =>
      intro _ ρ σ
      simp only [Tm.rename_case, substAll, ihe, ihl, ihr]
      congr 1
      · exact substAll_ext (fun _ => rfl) (fun i => Fin.cases rfl (fun _ => rfl) i) l
      · exact substAll_ext (fun _ => rfl) (fun i => Fin.cases rfl (fun _ => rfl) i) rr

/-- Substitution commutes with lifting. -/
theorem substAll_lift {n m : Nat} (ρ : ν → Tm ν' Φ m) (σ : Fin n → Tm ν' Φ m) (t : Tm ν Φ n) :
    substAll (fun x => Tm.lift (ρ x)) (Tm.upSub σ) (Tm.lift t) = Tm.lift (substAll ρ σ t) :=
  (substAll_rename Fin.succ t _ _).trans (rename_substAll Fin.succ ρ σ t).symm

theorem substAll_lift_lift {n m : Nat} (ρ : ν → Tm ν' Φ m) (σ : Fin n → Tm ν' Φ m)
    (t : Tm ν Φ n) :
    substAll (fun x => Tm.lift (Tm.lift (ρ x))) (Tm.upSub (Tm.upSub σ)) (Tm.lift (Tm.lift t)) =
      Tm.lift (Tm.lift (substAll ρ σ t)) := by
  rw [substAll_lift (fun x => Tm.lift (ρ x)), substAll_lift]

theorem upSub_substAll {n m k : Nat} (ρ' : ν' → Tm ν'' Φ k) (σ' : Fin m → Tm ν'' Φ k)
    (σ : Fin n → Tm ν' Φ m) (i : Fin (n + 1)) :
    substAll (fun x => Tm.lift (ρ' x)) (Tm.upSub σ') (Tm.upSub σ i) =
      Tm.upSub (fun j => substAll ρ' σ' (σ j)) i :=
  Fin.cases rfl (fun j => substAll_lift ρ' σ' (σ j)) i

/-- **Composition of environment substitutions.** -/
theorem substAll_substAll {n : Nat} (t : Tm ν Φ n) :
    ∀ {m k : Nat} (ρ' : ν' → Tm ν'' Φ k) (σ' : Fin m → Tm ν'' Φ k) (ρ : ν → Tm ν' Φ m)
      (σ : Fin n → Tm ν' Φ m),
      substAll ρ' σ' (substAll ρ σ t) =
        substAll (fun x => substAll ρ' σ' (ρ x)) (fun i => substAll ρ' σ' (σ i)) t := by
  induction t with
  | fv | bv | unit => intro _ _ _ _ _ _; rfl
  | op _ _ ih => intro _ _ ρ' σ' ρ σ; simp only [substAll, ih]
  | inl _ ih => intro _ _ ρ' σ' ρ σ; simp only [substAll, ih]
  | inr _ ih => intro _ _ ρ' σ' ρ σ; simp only [substAll, ih]
  | abort _ ih => intro _ _ ρ' σ' ρ σ; simp only [substAll, ih]
  | pair _ _ iha ihb => intro _ _ ρ' σ' ρ σ; simp only [substAll, iha, ihb]
  | let₁ a b iha ihb =>
      intro _ _ ρ' σ' ρ σ
      simp only [substAll, iha, ihb]
      congr 1
      exact substAll_ext (fun x => substAll_lift ρ' σ' (ρ x)) (upSub_substAll ρ' σ' σ) b
  | let₂ a c iha ihc =>
      intro _ _ ρ' σ' ρ σ
      simp only [substAll, iha, ihc]
      congr 1
      refine substAll_ext (fun x => substAll_lift_lift ρ' σ' (ρ x)) (fun i => ?_) c
      rw [upSub_substAll (fun x => Tm.lift (ρ' x)) (Tm.upSub σ')]
      exact congrFun (congrArg Tm.upSub (funext (upSub_substAll ρ' σ' σ))) i
  | case e l r ihe ihl ihr =>
      intro _ _ ρ' σ' ρ σ
      simp only [substAll, ihe, ihl, ihr]
      congr 1
      · exact substAll_ext (fun x => substAll_lift ρ' σ' (ρ x)) (upSub_substAll ρ' σ' σ) l
      · exact substAll_ext (fun x => substAll_lift ρ' σ' (ρ x)) (upSub_substAll ρ' σ' σ) r

/-- Bound substitution is environment substitution fixing the names. -/
theorem substAll_fv {n : Nat} (t : Tm ν Φ n) :
    ∀ {m : Nat} (θ : Fin n → Tm ν Φ m), substAll Tm.fv θ t = Tm.bsubst θ t := by
  induction t with
  | fv | bv | unit => intro _ _; rfl
  | op _ _ ih => intro _ θ; simp only [substAll, Tm.bsubst_op, ih]
  | inl _ ih => intro _ θ; simp only [substAll, Tm.bsubst_inl, ih]
  | inr _ ih => intro _ θ; simp only [substAll, Tm.bsubst_inr, ih]
  | abort _ ih => intro _ θ; simp only [substAll, Tm.bsubst_abort, ih]
  | pair _ _ iha ihb => intro _ θ; simp only [substAll, Tm.bsubst_pair, iha, ihb]
  | let₁ a b iha ihb =>
      intro _ θ
      simp only [substAll, Tm.bsubst_let₁, iha, ← ihb]
      rfl
  | let₂ a c iha ihc =>
      intro _ θ
      simp only [substAll, Tm.bsubst_let₂, iha, ← ihc]
      rfl
  | case e l r ihe ihl ihr =>
      intro _ θ
      simp only [substAll, Tm.bsubst_case, ihe, ← ihl, ← ihr]
      rfl

/-- The identity environment substitution. -/
theorem substAll_id {n : Nat} (t : Tm ν Φ n) : substAll Tm.fv Tm.bv t = t := by
  rw [substAll_fv, Tm.bsubst_id]

/-- Environment substitution after a bound substitution. -/
theorem substAll_bsubst {n m k : Nat} (ρ : ν → Tm ν' Φ k) (σ : Fin m → Tm ν' Φ k)
    (θ : Fin n → Tm ν Φ m) (t : Tm ν Φ n) :
    substAll ρ σ (Tm.bsubst θ t) = substAll ρ (fun i => substAll ρ σ (θ i)) t := by
  rw [← substAll_fv, substAll_substAll]
  rfl

theorem bsubst_inst_lift {n : Nat} (a : Tm ν Φ n) (t : Tm ν Φ n) :
    Tm.bsubst (Fin.cases a (fun i => .bv i)) (Tm.lift t) = t := by
  rw [Tm.lift, Tm.bsubst_rename]
  exact Tm.bsubst_id t

/-- Environment substitution commutes with instantiation. -/
theorem substAll_instantiate {n m : Nat} (ρ : ν → Tm ν' Φ m) (σ : Fin n → Tm ν' Φ m)
    (b : Tm ν Φ (n + 1)) (a : Tm ν Φ n) :
    substAll ρ σ (Tm.instantiate b a) =
      Tm.instantiate (substAll (fun x => Tm.lift (ρ x)) (Tm.upSub σ) b) (substAll ρ σ a) := by
  rw [Tm.instantiate, substAll_bsubst, Tm.instantiate, bsubst_substAll]
  refine substAll_ext (fun x => (bsubst_inst_lift _ _).symm) (fun i => ?_) b
  exact Fin.cases rfl (fun j => (bsubst_inst_lift _ (σ j)).symm) i

theorem rename_under_lift {n : Nat} (t : Tm ν' Φ n) :
    Tm.rename (Fin.cases 0 (fun i => Fin.succ (Fin.succ i))) (Tm.lift t) =
      Tm.lift (Tm.lift t) := by
  simp only [Tm.lift, Tm.rename_comp]
  rfl

theorem rename_underTwo_lift_lift {n : Nat} (t : Tm ν' Φ n) :
    Tm.rename (Fin.cases 0 (Fin.cases 1 (fun i => Fin.succ (Fin.succ (Fin.succ i)))))
        (Tm.lift (Tm.lift t)) = Tm.lift (Tm.lift (Tm.lift t)) := by
  simp only [Tm.lift, Tm.rename_comp]
  rfl

/-- Environment substitution commutes with inserting a binder under the newest one. -/
theorem substAll_underBinder {n m : Nat} (ρ : ν → Tm ν' Φ m) (σ : Fin n → Tm ν' Φ m)
    (c : Tm ν Φ (n + 1)) :
    substAll (fun x => Tm.lift (Tm.lift (ρ x))) (Tm.upSub (Tm.upSub σ)) (Tm.underBinder c) =
      Tm.underBinder (substAll (fun x => Tm.lift (ρ x)) (Tm.upSub σ) c) := by
  rw [Tm.underBinder, substAll_rename, Tm.underBinder, rename_substAll]
  refine substAll_ext (fun x => (rename_under_lift (ρ x)).symm) (fun i => ?_) c
  exact Fin.cases rfl (fun j => (rename_under_lift (σ j)).symm) i

/-- Environment substitution commutes with inserting a binder under the newest two. -/
theorem substAll_underTwoBinders {n m : Nat} (ρ : ν → Tm ν' Φ m) (σ : Fin n → Tm ν' Φ m)
    (c : Tm ν Φ (n + 2)) :
    substAll (fun x => Tm.lift (Tm.lift (Tm.lift (ρ x)))) (Tm.upSub (Tm.upSub (Tm.upSub σ)))
        (Tm.underTwoBinders c) =
      Tm.underTwoBinders (substAll (fun x => Tm.lift (Tm.lift (ρ x))) (Tm.upSub (Tm.upSub σ)) c) := by
  rw [Tm.underTwoBinders, substAll_rename, Tm.underTwoBinders, rename_substAll]
  refine substAll_ext (fun x => (rename_underTwo_lift_lift (ρ x)).symm) (fun i => ?_) c
  exact Fin.cases rfl (fun j => Fin.cases rfl (fun k => (rename_underTwo_lift_lift (σ k)).symm) j) i

/-! ## Purity -/

theorem pure_substAll {n : Nat} {t : Tm ν Φ n} (h : Pure pe t) :
    ∀ {m : Nat} {ρ : ν → Tm ν' Φ m} {σ : Fin n → Tm ν' Φ m},
      (∀ x, Pure pe (ρ x)) → (∀ i, Pure pe (σ i)) → Pure pe (substAll ρ σ t) := by
  induction h with
  | fv => intro _ _ _ hρ _; exact hρ _
  | bv => intro _ _ _ _ hσ; exact hσ _
  | op hf _ ih => intro _ _ _ hρ hσ; exact .op hf (ih hρ hσ)
  | let₁ _ _ iha ihb =>
      intro _ _ _ hρ hσ
      exact .let₁ (iha hρ hσ) (ihb (fun x => (hρ x).lift) (PureSubst.up hσ))
  | unit => intro _ _ _ _ _; exact .unit
  | pair _ _ iha ihb => intro _ _ _ hρ hσ; exact .pair (iha hρ hσ) (ihb hρ hσ)
  | let₂ _ _ iha ihb =>
      intro _ _ _ hρ hσ
      exact .let₂ (iha hρ hσ)
        (ihb (fun x => (hρ x).lift.lift) (PureSubst.up (PureSubst.up hσ)))
  | inl _ ih => intro _ _ _ hρ hσ; exact .inl (ih hρ hσ)
  | inr _ ih => intro _ _ _ hρ hσ; exact .inr (ih hρ hσ)
  | case _ _ _ ihe ihl ihr =>
      intro _ _ _ hρ hσ
      exact .case (ihe hρ hσ) (ihl (fun x => (hρ x).lift) (PureSubst.up hσ))
        (ihr (fun x => (hρ x).lift) (PureSubst.up hσ))
  | abort _ ih => intro _ _ _ hρ hσ; exact .abort (ih hρ hσ)

/-! ## The core axioms -/

theorem structural_substAll {n m : Nat} {a b : Tm ν Φ n} {ρ : ν → Tm ν' Φ m}
    {σ : Fin n → Tm ν' Φ m} (h : StructuralAxiom pe a b) (hρ : ∀ x, Pure pe (ρ x))
    (hσ : ∀ i, Pure pe (σ i)) :
    StructuralAxiom pe (substAll ρ σ a) (substAll ρ σ b) := by
  cases h with
  | letBeta hp =>
      simpa only [substAll, substAll_instantiate] using
        (StructuralAxiom.letBeta (b := substAll (fun x => Tm.lift (ρ x)) (Tm.upSub σ) _)
          (pure_substAll pe hp hρ hσ))
  | letEta _ => exact .letEta _
  | unitEta _ => exact .unitEta _
  | pairBeta a b c =>
      simpa only [substAll, substAll_lift] using
        (StructuralAxiom.pairBeta (pureEff := pe) (substAll ρ σ a) (substAll ρ σ b)
          (substAll (fun x => Tm.lift (Tm.lift (ρ x))) (Tm.upSub (Tm.upSub σ)) c))
  | pairEta _ => exact .pairEta _
  | caseBetaL e l r => exact .caseBetaL _ _ _
  | caseBetaR e l r => exact .caseBetaR _ _ _
  | caseEta e => exact .caseEta _
  | emptyInitial a b c => exact .emptyInitial _ _ _

omit [HasEff Φ ε] in
theorem sequencing_substAll {n m : Nat} {a b : Tm ν Φ n} (h : SequencingAxiom pe a b)
    (ρ : ν → Tm ν' Φ m) (σ : Fin n → Tm ν' Φ m) :
    SequencingAxiom pe (substAll ρ σ a) (substAll ρ σ b) := by
  cases h with
  | bindOp a c =>
      simpa only [substAll, substAll_underBinder, Tm.upSub_zero] using
        (SequencingAxiom.bindOp (pureEff := pe) (substAll ρ σ a)
          (substAll (fun x => Tm.lift (ρ x)) (Tm.upSub σ) c))
  | bindLet a b c =>
      simpa only [substAll, substAll_underBinder, Tm.upSub_zero] using
        (SequencingAxiom.bindLet (pureEff := pe) (substAll ρ σ a)
          (substAll (fun x => Tm.lift (ρ x)) (Tm.upSub σ) b)
          (substAll (fun x => Tm.lift (ρ x)) (Tm.upSub σ) c))
  | bindLetPair e c d =>
      have hu := substAll_underBinder (fun x => Tm.lift (ρ x)) (Tm.upSub σ) (Tm.underBinder d)
      rw [substAll_underBinder ρ σ d] at hu
      simpa only [substAll, hu] using
        (SequencingAxiom.bindLetPair (pureEff := pe) (substAll ρ σ e)
          (substAll (fun x => Tm.lift (Tm.lift (ρ x))) (Tm.upSub (Tm.upSub σ)) c)
          (substAll (fun x => Tm.lift (ρ x)) (Tm.upSub σ) d))
  | bindPair a c =>
      simpa only [substAll, substAll_underTwoBinders, Tm.upSub_zero] using
        (SequencingAxiom.bindPair (pureEff := pe) (substAll ρ σ a)
          (substAll (fun x => Tm.lift (Tm.lift (ρ x))) (Tm.upSub (Tm.upSub σ)) c))
  | bindLetCase e l r d =>
      simpa only [substAll, substAll_underBinder, Tm.upSub_zero] using
        (SequencingAxiom.bindLetCase (pureEff := pe) (substAll ρ σ e)
          (substAll (fun x => Tm.lift (ρ x)) (Tm.upSub σ) l)
          (substAll (fun x => Tm.lift (ρ x)) (Tm.upSub σ) r)
          (substAll (fun x => Tm.lift (ρ x)) (Tm.upSub σ) d))
  | bindCase e l r =>
      simpa only [substAll, substAll_underBinder, Tm.upSub_zero] using
        (SequencingAxiom.bindCase (pureEff := pe) (substAll ρ σ e)
          (substAll (fun x => Tm.lift (ρ x)) (Tm.upSub σ) l)
          (substAll (fun x => Tm.lift (ρ x)) (Tm.upSub σ) r))

theorem core_substAll {n m : Nat} {a b : Tm ν Φ n} {ρ : ν → Tm ν' Φ m}
    {σ : Fin n → Tm ν' Φ m} (h : CoreAxiom pe a b) (hρ : ∀ x, Pure pe (ρ x))
    (hσ : ∀ i, Pure pe (σ i)) :
    CoreAxiom pe (substAll ρ σ a) (substAll ρ σ b) := by
  cases h with
  | structural h => exact .structural (structural_substAll pe h hρ hσ)
  | sequencing h => exact .sequencing (sequencing_substAll pe h ρ σ)

/-! ## Typed transport -/

variable [DecidableEq ν] [DecidableEq ν']

theorem envSubst_up {Γ : Ctx ν τ} {Γ' : Ctx ν' τ} {n m : Nat} {β : BoundCtx τ n}
    {δ : BoundCtx τ m} {ρ : ν → Tm ν' Φ m} {σ : Fin n → Tm ν' Φ m}
    (s : PureEnvSubst pe Γ Γ' β δ ρ σ) (A : τ) :
    PureEnvSubst pe Γ Γ' (β.snoc A) (δ.snoc A) (fun x => Tm.lift (ρ x)) (Tm.upSub σ) where
  free_typed h := (s.free_typed h).lift
  free_pure x := (s.free_pure x).lift
  bound_typed := upSub_hasType s.bound_typed A
  bound_pure := PureSubst.up s.bound_pure

theorem envSubst_hasType {Γ : Ctx ν τ} {Γ' : Ctx ν' τ} {n m : Nat} {β : BoundCtx τ n}
    {δ : BoundCtx τ m} {ρ : ν → Tm ν' Φ m} {σ : Fin n → Tm ν' Φ m}
    (s : PureEnvSubst pe Γ Γ' β δ ρ σ) {t : Tm ν Φ n} {A : τ} (ht : HasType Φ Γ β t A) :
    HasType Φ Γ' δ (substAll ρ σ t) A :=
  substAll_hasType ht s.free_typed s.bound_typed

/-- **Typed pure environment substitution preserves exact equivalence.** -/
theorem equiv_substAll {Γ : Ctx ν τ} {Γ' : Ctx ν' τ} {n : Nat} {β : BoundCtx τ n}
    {a b : Tm ν Φ n} {A : τ} (h : Eqv pe Γ β a b A) :
    ∀ {m : Nat} {δ : BoundCtx τ m} {ρ : ν → Tm ν' Φ m} {σ : Fin n → Tm ν' Φ m},
      PureEnvSubst pe Γ Γ' β δ ρ σ → Eqv pe Γ' δ (substAll ρ σ a) (substAll ρ σ b) A := by
  induction h with
  | refl h => intro _ _ _ _ s; exact .refl (envSubst_hasType pe s h)
  | symm _ ih => intro _ _ _ _ s; exact .symm (ih s)
  | trans _ _ ih ik => intro _ _ _ _ s; exact .trans (ih s) (ik s)
  | op _ ih => intro _ _ _ _ s; exact .op (ih s)
  | let₁ _ _ iha ihb => intro _ _ _ _ s; exact .let₁ (iha s) (ihb (envSubst_up pe s _))
  | unit => intro _ _ _ _ _; exact .unit
  | pair _ _ iha ihb => intro _ _ _ _ s; exact .pair (iha s) (ihb s)
  | let₂ _ _ iha ihb => intro _ _ _ _ s; exact .let₂ (iha s) (ihb (envSubst_up pe (envSubst_up pe s _) _))
  | inl _ ih => intro _ _ _ _ s; exact .inl (ih s)
  | inr _ ih => intro _ _ _ _ s; exact .inr (ih s)
  | case _ _ _ ihe ihl ihr =>
      intro _ _ _ _ s; exact .case (ihe s) (ihl (envSubst_up pe s _)) (ihr (envSubst_up pe s _))
  | abort _ ih => intro _ _ _ _ s; exact .abort (ih s)
  | ax hax ha hb =>
      intro _ _ _ _ s
      exact .ax (core_substAll pe hax s.free_pure s.bound_pure) (envSubst_hasType pe s ha) (envSubst_hasType pe s hb)

/-- **Typed pure environment substitution preserves directed refinement**, when
the primitive theory is mapped into the target theory. -/
theorem refinement_substAll_typed {Γ : Ctx ν τ} {Γ' : Ctx ν' τ} {R : TypedRelation ν Φ τ}
    {R' : TypedRelation ν' Φ τ}
    (hR : ∀ {n m : Nat} {β : BoundCtx τ n} {δ : BoundCtx τ m} {a b : Tm ν Φ n} {A : τ}
      {ρ : ν → Tm ν' Φ m} {σ : Fin n → Tm ν' Φ m},
      PureEnvSubst pe Γ Γ' β δ ρ σ → R β a b A → HasType Φ Γ β a A → HasType Φ Γ β b A →
        R' δ (substAll ρ σ a) (substAll ρ σ b) A)
    {n : Nat} {β : BoundCtx τ n} {a b : Tm ν Φ n} {A : τ} (h : Refinement pe Γ R β a b A) :
    ∀ {m : Nat} {δ : BoundCtx τ m} {ρ : ν → Tm ν' Φ m} {σ : Fin n → Tm ν' Φ m},
      PureEnvSubst pe Γ Γ' β δ ρ σ →
        Refinement pe Γ' R' δ (substAll ρ σ a) (substAll ρ σ b) A := by
  induction h with
  | equiv h => intro _ _ _ _ s; exact .equiv (equiv_substAll pe h s)
  | primitive h ha hb =>
      intro _ _ _ _ s
      exact .primitive (hR s h ha hb) (envSubst_hasType pe s ha) (envSubst_hasType pe s hb)
  | trans _ _ ih ik => intro _ _ _ _ s; exact .trans (ih s) (ik s)
  | op _ ih => intro _ _ _ _ s; exact .op (ih s)
  | let₁ _ _ iha ihb => intro _ _ _ _ s; exact .let₁ (iha s) (ihb (envSubst_up pe s _))
  | pair _ _ iha ihb => intro _ _ _ _ s; exact .pair (iha s) (ihb s)
  | let₂ _ _ iha ihb => intro _ _ _ _ s; exact .let₂ (iha s) (ihb (envSubst_up pe (envSubst_up pe s _) _))
  | inl _ ih => intro _ _ _ _ s; exact .inl (ih s)
  | inr _ ih => intro _ _ _ _ s; exact .inr (ih s)
  | case _ _ _ ihe ihl ihr =>
      intro _ _ _ _ s; exact .case (ihe s) (ihl (envSubst_up pe s _)) (ihr (envSubst_up pe s _))
  | abort _ ih => intro _ _ _ _ s; exact .abort (ih s)

theorem refinement_substAll {Γ : Ctx ν τ} {Γ' : Ctx ν' τ} {R : TypedRelation ν Φ τ}
    {R' : TypedRelation ν' Φ τ}
    (hR : ∀ {n m : Nat} {β : BoundCtx τ n} {δ : BoundCtx τ m} {a b : Tm ν Φ n} {A : τ}
      {ρ : ν → Tm ν' Φ m} {σ : Fin n → Tm ν' Φ m},
      PureEnvSubst pe Γ Γ' β δ ρ σ → R β a b A → R' δ (substAll ρ σ a) (substAll ρ σ b) A)
    {n : Nat} {β : BoundCtx τ n} {a b : Tm ν Φ n} {A : τ} (h : Refinement pe Γ R β a b A) :
    ∀ {m : Nat} {δ : BoundCtx τ m} {ρ : ν → Tm ν' Φ m} {σ : Fin n → Tm ν' Φ m},
      PureEnvSubst pe Γ Γ' β δ ρ σ →
        Refinement pe Γ' R' δ (substAll ρ σ a) (substAll ρ σ b) A :=
  refinement_substAll_typed pe (fun s h _ _ => hR s h) h

/-- Abort sequencing is stable under typed pure environment substitution. -/
theorem abortSequence_substAll {Γ : Ctx ν τ} {Γ' : Ctx ν' τ} {n m : Nat} {β : BoundCtx τ n}
    {δ : BoundCtx τ m} {a b : Tm ν Φ n} {A : τ} {ρ : ν → Tm ν' Φ m} {σ : Fin n → Tm ν' Φ m}
    (s : PureEnvSubst pe Γ Γ' β δ ρ σ) (h : AbortSequence Γ β a b A) :
    AbortSequence Γ' δ (substAll ρ σ a) (substAll ρ σ b) A := by
  cases h with
  | sequence ha => exact .sequence (envSubst_hasType pe s ha)
  | unsequence ha => exact .unsequence (envSubst_hasType pe s ha)

end Silmaril.Isotope.LetCase.Syntactic.EnvSubstProofs
