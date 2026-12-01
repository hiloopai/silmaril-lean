module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.Defs
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Substitution
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.Extensional

/-! # Repaired request normal forms over symbolic inputs -/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop

open LocallyNameless (AbortEquiv Derivation Equiv HasType Refinement Tm TypedSubst)
open Reply (Γ₀)
open scoped LetSeq.StraightLine.Structural

variable {α Φ : Type} [HasTy Φ (Ty α)] {n : Nat} {Δ : BoundCtx (Ty α) n}
set_option backward.isDefEq.respectTransparency false

theorem assignment_typed {m : Nat} {β : BoundCtx (Ty α) m} (ρ : Assignment β Δ) :
    TypedSubst (Γ := Γ₀) β Δ (ρ.terms (Φ := Φ)) :=
  fun i => symbol_typed (ρ i)

omit [HasTy Φ (Ty α)] in
theorem Assignment.instantiate {m : Nat} {β : BoundCtx (Ty α) m} {A : Ty α}
    (ρ : Assignment β Δ) (v : Symbol Δ A) (k : Tm Empty Φ (m + 1)) :
    Tm.instantiate (k.bsubst (Tm.upSub ρ.terms)) v.term = k.bsubst (ρ.snoc v).terms := by
  rw [instantiate_up]
  exact Tm.bsubst_congr (Fin.cases rfl (fun _ => rfl)) k

/-- A literal as a symbolic value. -/
def Literal.symbol {A : Ty α} : Literal A → Symbol Δ A
  | .unit => .unit
  | .pair a b => .pair a.symbol b.symbol
  | .inl a => .inl a.symbol
  | .inr b => .inr b.symbol

omit [HasTy Φ (Ty α)] in
theorem Literal.symbol_term {A : Ty α} (x : Literal A) :
    (x.symbol (Δ := Δ)).term = (x.term : Tm Empty Φ n) := by
  induction x <;> simp [Literal.symbol, Symbol.term, Literal.term, *]

private theorem replay_pair {m : Nat} {β : BoundCtx (Ty α) m} {A B D : Ty α}
    {k : Tm Empty Φ (m + 2)} (ρ : Assignment β Δ) (a : Symbol Δ A) (b : Symbol Δ B)
    (hk : HasType Φ Γ₀ ((β.snoc A).snoc B) k D) :
    Equiv false Γ₀ Δ
      (.let₂ (.pair a.term b.term) (k.bsubst (Tm.upSub (Tm.upSub ρ.terms))))
      (k.bsubst ((ρ.snoc a).snoc b).terms) D := by
  have typed : HasType Φ Γ₀ ((Δ.snoc A).snoc B)
      (k.bsubst (Tm.upSub (Tm.upSub ρ.terms))) D :=
    hk.bsubst (((assignment_typed (Φ := Φ) ρ).up A).up B)
  have left : HasType Φ Γ₀ Δ a.term A := symbol_typed a
  have right : HasType Φ Γ₀ Δ b.term B := symbol_typed b
  have inner := Equiv.letBeta (pureEff := false) b.pure.lift right.lift typed
  have outer := Equiv.letBeta a.pure left inner.hasType.2
  have openBoth : Tm.instantiate (Tm.instantiate (k.bsubst (Tm.upSub (Tm.upSub ρ.terms)))
      b.term.lift) a.term = k.bsubst ((ρ.snoc a).snoc b).terms := by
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

private theorem prepend_eq {A : Ty α} {t u : Tm Empty Φ n}
    (eq : AbortEquiv false Γ₀ Δ t u A) (hu : Normalizes Δ A u) : Normalizes Δ A t := by
  obtain ⟨v, h, replay⟩ := hu
  exact ⟨v, h, eq.trans replay⟩

private theorem normal_value {A : Ty α} (a : Symbol Δ A) : Normalizes Δ A (a.term (Φ := Φ)) :=
  ⟨_, .ret a, Refinement.refl (symbol_typed a)⟩

theorem bind_replay_proof {A B : Ty α} {t : Tm Empty Φ n} {k : Tm Empty Φ (n + 1)}
    (p : Head Δ A t) (dk : HasType Φ Γ₀ (Δ.snoc A) k B)
    (cont : ∀ x : Symbol Δ A, Normalizes Δ B (Tm.instantiate k x.term)) :
    Normalizes Δ B (.let₁ t k) := by
  induction p with
  | ret v => exact prepend_eq (.equiv (Equiv.letBeta v.pure (symbol_typed v) dk)) (cont v)
  | @request f arg body typed next heads replay ih =>
    have finish (x : Literal (instrTrg (τ := Ty α) f)) :
        Normalizes Δ B (Tm.instantiate (.let₁ body k.underBinder) x.term) := by
      change Normalizes Δ B (.let₁ (Tm.instantiate body x.term)
        (k.underBinder.bsubst (Tm.upSub (Fin.cases (x.term : Tm Empty Φ n) fun i => .bv i))))
      rw [open_underBinder]
      exact prepend_eq (.let₁ (replay x) (Refinement.refl dk)) (ih x)
    choose next' heads' replay' using finish
    obtain ⟨weakened⟩ := Derivation.ofHasType (dk.underBinder (X := instrTrg (τ := Ty α) f))
    exact ⟨_, .request f arg (.let₁ typed weakened) next' heads' replay',
      .equiv (Equiv.bindLet (.op (symbol_typed arg)) typed.toHasType dk)⟩

private theorem request_head (f : Φ) (a : Symbol Δ (instrSrc (τ := Ty α) f)) :
    Normalizes Δ (instrTrg (τ := Ty α) f) (.op f a.term) :=
  ⟨_, .request f a (.bv (ι := 0)) (fun x => x.symbol.term) (fun x => .ret x.symbol)
    (fun x => by
      rw [Literal.symbol_term]
      exact Refinement.refl (Literal.derivation x).toHasType),
    .equiv (Equiv.letEta (.op (symbol_typed a))).symm⟩

private theorem split_argument {t : Tm Empty Φ n} (f : Φ)
    (ht : HasType Φ Γ₀ Δ t (instrSrc (τ := Ty α) f)) :
    Equiv false Γ₀ Δ (.op f t) (.let₁ t (.op f (.bv 0))) (instrTrg (τ := Ty α) f) := by
  have slot : HasType Φ Γ₀ (Δ.snoc (instrSrc f)) (.bv 0) (instrSrc f) :=
    HasType.bv (β := (Δ.snoc (instrSrc (τ := Ty α) f))) (ι := 0)
  have bt : HasType Φ Γ₀ (Δ.snoc (instrSrc f)) (.op f (.bv 0)) (instrTrg f) := .op slot
  have split := (Equiv.letEta (pureEff := false) (HasType.op (f := f) ht)).symm.trans
    (Equiv.bindOp ht (HasType.bv (ι := 0)))
  exact split.trans (.let₁ (.refl ht) (Equiv.letEta bt))

private theorem normalize_pair {A B : Ty α} {l r : Tm Empty Φ n}
    (left : Head Δ A l) (right : Head Δ B r) : Normalizes Δ (.product A B) (.pair l r) := by
  have hl := left.typing.toHasType
  have hr := right.typing.toHasType
  have pairVars : HasType Φ Γ₀ ((Δ.snoc A).snoc B) (.pair (.bv 1) (.bv 0)) (.product A B) :=
    .pair .bv .bv
  apply prepend_eq (.equiv ((Equiv.pairEta (pureEff := false) (.pair hl hr)).symm.trans
    (Equiv.pairBeta hl hr pairVars)))
  apply bind_replay_proof left (.let₁ hr.lift pairVars)
  intro a
  change Normalizes Δ (.product A B) (.let₁ (Tm.instantiate r.lift a.term) (.pair a.term.lift (.bv 0)))
  rw [open_lift]
  have body : HasType Φ Γ₀ (Δ.snoc B) (.pair a.term.lift (.bv 0)) (.product A B) :=
    .pair (symbol_typed a).lift .bv
  apply bind_replay_proof right body
  intro b
  change Normalizes Δ (.product A B) (.pair (Tm.instantiate a.term.lift b.term) b.term)
  rw [open_lift]
  exact normal_value (.pair a b)

private theorem normalize_inl {A B : Ty α} {t : Tm Empty Φ n}
    (p : Head Δ A t) : Normalizes Δ (.coprod A B) (.inl t) := by
  have l : HasType Φ Γ₀ (Δ.snoc A) (.inl (.bv 0)) (.coprod A B) := .inl .bv
  have r : HasType Φ Γ₀ (Δ.snoc B) (.inr (.bv 0)) (.coprod A B) := .inr .bv
  have inj : HasType Φ Γ₀ Δ (.inl t) (.coprod A B) := .inl p.typing.toHasType
  apply prepend_eq (.equiv ((Equiv.caseEta (pureEff := false) inj).symm.trans
    (Equiv.caseBetaL p.typing.toHasType l r)))
  apply bind_replay_proof p l
  intro x
  exact normal_value (.inl x)

private theorem normalize_inr {A B : Ty α} {t : Tm Empty Φ n}
    (p : Head Δ B t) : Normalizes Δ (.coprod A B) (.inr t) := by
  have l : HasType Φ Γ₀ (Δ.snoc A) (.inl (.bv 0)) (.coprod A B) := .inl .bv
  have r : HasType Φ Γ₀ (Δ.snoc B) (.inr (.bv 0)) (.coprod A B) := .inr .bv
  have inj : HasType Φ Γ₀ Δ (.inr t) (.coprod A B) := .inr p.typing.toHasType
  apply prepend_eq (.equiv ((Equiv.caseEta (pureEff := false) inj).symm.trans
    (Equiv.caseBetaR p.typing.toHasType l r)))
  apply bind_replay_proof p r
  intro x
  exact normal_value (.inr x)

/-- Evaluate symbolic inputs by induction on the exact native typing. Empty
elimination is first sequenced after its scrutinee, whose head then ends in
requests; an empty reply leaves nothing to continue. -/
theorem normalize_proof {m : Nat} {β : BoundCtx (Ty α) m} {t : Tm Empty Φ m} {A : Ty α}
    (d : Derivation Φ Γ₀ β t A) (ρ : Assignment β Δ) :
    Normalizes Δ A (t.bsubst ρ.terms) := by
  induction d generalizing n with
  | @fv _ _ x _ _ => exact x.elim
  | bv => exact normal_value (ρ _)
  | unit => exact normal_value .unit
  | @op _ _ f t arg ih =>
    obtain ⟨u, p, hu⟩ := ih ρ
    apply prepend_eq (.op hu)
    apply prepend_eq (.equiv (split_argument f p.typing.toHasType))
    apply bind_replay_proof p (HasType.op (f := f) (HasType.bv (ι := 0)))
    exact request_head f
  | @let₁ _ _ t k A B a b iha ihb =>
    obtain ⟨u, p, hu⟩ := iha ρ
    have body : HasType Φ Γ₀ (Δ.snoc A) (k.bsubst (Tm.upSub ρ.terms)) B :=
      b.toHasType.bsubst ((assignment_typed (Φ := Φ) ρ).up A)
    apply prepend_eq (.let₁ hu (Refinement.refl body))
    apply bind_replay_proof p body
    intro x
    rw [Assignment.instantiate]
    exact ihb (ρ.snoc x)
  | @let₂ _ _ t k A B D a b iha ihb =>
    obtain ⟨u, p, hu⟩ := iha ρ
    let body := k.bsubst (Tm.upSub (Tm.upSub ρ.terms))
    have hb : HasType Φ Γ₀ ((Δ.snoc A).snoc B) body D :=
      b.toHasType.bsubst (((assignment_typed (Φ := Φ) ρ).up A).up B)
    apply prepend_eq ((Refinement.let₂ hu (Refinement.refl hb)).trans
      (.equiv (Equiv.bindPair p.typing.toHasType hb)))
    apply bind_replay_proof p (HasType.let₂ .bv hb.underTwoBinders)
    intro x
    cases x with
    | pair l r =>
      change Normalizes Δ D (.let₂ (.pair l.term r.term)
        (body.underTwoBinders.bsubst (Tm.upSub (Tm.upSub (Fin.cases
          (Tm.pair l.term r.term : Tm Empty Φ n) (fun i => .bv i))))))
      rw [open_underTwoBinders]
      exact prepend_eq (.equiv (replay_pair ρ l r b.toHasType)) (ihb ((ρ.snoc l).snoc r))
  | pair a b iha ihb =>
    obtain ⟨u, left, hu⟩ := iha ρ
    obtain ⟨v, right, hv⟩ := ihb ρ
    exact prepend_eq (.pair hu hv) (normalize_pair left right)
  | inl a ih =>
    obtain ⟨u, p, hu⟩ := ih ρ
    exact prepend_eq (.inl hu) (normalize_inl p)
  | inr a ih =>
    obtain ⟨u, p, hu⟩ := ih ρ
    exact prepend_eq (.inr hu) (normalize_inr p)
  | @case _ _ e l r A B D scr dl dr ih ihl ihr =>
    obtain ⟨u, p, hu⟩ := ih ρ
    let l' := l.bsubst (Tm.upSub ρ.terms)
    let r' := r.bsubst (Tm.upSub ρ.terms)
    have hl : HasType Φ Γ₀ (Δ.snoc A) l' D :=
      dl.toHasType.bsubst ((assignment_typed (Φ := Φ) ρ).up A)
    have hr : HasType Φ Γ₀ (Δ.snoc B) r' D :=
      dr.toHasType.bsubst ((assignment_typed (Φ := Φ) ρ).up B)
    apply prepend_eq ((Refinement.case hu (Refinement.refl hl) (Refinement.refl hr)).trans
      (.equiv (Equiv.bindCase p.typing.toHasType hl hr)))
    apply bind_replay_proof p (HasType.case .bv hl.underBinder hr.underBinder)
    intro x
    change Normalizes Δ D (.case x.term
      (l'.underBinder.bsubst (Tm.upSub (Fin.cases x.term (fun i => .bv i))))
      (r'.underBinder.bsubst (Tm.upSub (Fin.cases x.term (fun i => .bv i)))))
    rw [open_underBinder, open_underBinder]
    cases x with
    | inl a =>
      have beta := Equiv.letBeta (pureEff := false) a.pure (symbol_typed a) hl
      change Equiv false Γ₀ Δ _ (Tm.instantiate (l.bsubst (Tm.upSub ρ.terms)) a.term) _ at beta
      rw [Assignment.instantiate] at beta
      exact prepend_eq (.equiv ((Equiv.caseBetaL (symbol_typed a) hl hr).trans beta))
        (ihl (ρ.snoc a))
    | inr b =>
      have beta := Equiv.letBeta (pureEff := false) b.pure (symbol_typed b) hr
      change Equiv false Γ₀ Δ _ (Tm.instantiate (r.bsubst (Tm.upSub ρ.terms)) b.term) _ at beta
      rw [Assignment.instantiate] at beta
      exact prepend_eq (.equiv ((Equiv.caseBetaR (symbol_typed b) hl hr).trans beta))
        (ihr (ρ.snoc b))
  | @abort _ _ t C a ih =>
    obtain ⟨u, p, hu⟩ := ih ρ
    have hp := p.typing.toHasType
    apply prepend_eq ((Refinement.abort hu).trans (AbortEquiv.sequence hp))
    apply bind_replay_proof p (HasType.abort .bv)
    intro x
    cases x

end Silmaril.Isotope.LetCase.Structural.Finite.Stop
