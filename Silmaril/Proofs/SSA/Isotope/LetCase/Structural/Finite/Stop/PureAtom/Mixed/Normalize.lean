module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Mixed.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Mixed.Shape
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.Pure
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Substitution

/-! # Request normal forms with declared-pure application nodes -/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.MixedProofs

open LocallyNameless (AbortEquiv Derivation Equiv HasType Refinement Tm TypedSubst)
open Reply (Γ₀)
open PureAtomProofs (FAssign fassign_typed free_typed free_pure replay_pair)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {n : Nat} {Δ : BoundCtx (Ty α) n}
set_option backward.isDefEq.respectTransparency false

section Rename

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem ofSymbol_term [HasTy Φ (Ty α)] [HasEff Φ ε] {A : Ty α} (v : Symbol Δ A) :
    (Free.ofSymbol (Φ := Φ) (pe := pe) v).term = (v.term : Tm Empty Φ n) := by
  induction v with
  | var => rfl
  | unit => rfl
  | pair _ _ iha ihb => exact congrArg₂ Tm.pair iha ihb
  | inl _ ih => exact congrArg Tm.inl ih
  | inr _ ih => exact congrArg Tm.inr ih

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem projTerm_rename {m : Nat} {T : Ty α} {a : α} (p : LeafPath T a) (w : Fin n → Fin m)
    (t : Tm Empty Φ n) : (projTerm p t).rename w = projTerm p (t.rename w) := by
  induction p generalizing n m with
  | here => rfl
  | fst p ih => exact ih w _
  | snd p ih => exact ih w _

theorem Free.rename_term {m : Nat} {Δ' : BoundCtx (Ty α) m} (w : BoundCtx.Renaming Δ Δ')
    {A : Ty α} (v : Free Φ pe Δ A) : (v.rename w).term = v.term.rename w.toFun := by
  induction v with
  | var => rfl
  | unit => rfl
  | pair _ _ iha ihb => exact congrArg₂ Tm.pair iha ihb
  | inl _ ih => exact congrArg Tm.inl ih
  | inr _ ih => exact congrArg Tm.inr ih
  | app f _ _ _ p x ih =>
    change projTerm p (.op f (x.rename w).term) = (projTerm p (.op f x.term)).rename w.toFun
    rw [projTerm_rename, ih]
    rfl

/-- Read an assignment through a renaming of its target context. -/
@[expose] def renameAssign {m n' : Nat} {β : BoundCtx (Ty α) m} {Δ' : BoundCtx (Ty α) n'}
    (ρ : FAssign Φ pe β Δ) (w : BoundCtx.Renaming Δ Δ') : FAssign Φ pe β Δ' :=
  fun i => (ρ i).rename w

private theorem rename_upSub {m n' : Nat} (σ : Fin m → Tm Empty Φ n) (w : Fin n → Fin n')
    (k : Tm Empty Φ (m + 1)) :
    (k.bsubst (Tm.upSub σ)).rename (Tm.up w) = k.bsubst (Tm.upSub (fun i => (σ i).rename w)) := by
  rw [Tm.rename_bsubst]
  apply Tm.bsubst_congr
  intro i
  refine Fin.cases rfl (fun j => ?_) i
  exact Tm.rename_lift w (σ j)

private theorem renameAssign_terms {m n' : Nat} {β : BoundCtx (Ty α) m}
    {Δ' : BoundCtx (Ty α) n'} (ρ : FAssign Φ pe β Δ) (w : BoundCtx.Renaming Δ Δ') :
    (renameAssign ρ w).terms = fun i => (ρ.terms i).rename w.toFun :=
  funext fun i => Free.rename_term w (ρ i)

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
private theorem rename_up_id {A : Ty α} (k : Tm Empty Φ (n + 1)) :
    k.rename ((BoundCtx.Renaming.id Δ).up A).toFun = k :=
  (Tm.rename_congr (Fin.cases rfl (fun _ => rfl)) k).trans (Tm.rename_id k)

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
private theorem rename_up_comp {m k' : Nat} {Δ' : BoundCtx (Ty α) m} {Δ'' : BoundCtx (Ty α) k'}
    (w : BoundCtx.Renaming Δ Δ') (w' : BoundCtx.Renaming Δ' Δ'') {A : Ty α}
    (k : Tm Empty Φ (n + 1)) :
    (k.rename (w.up A).toFun).rename (w'.up A).toFun = k.rename ((w.comp w').up A).toFun := by
  rw [Tm.rename_comp]
  exact Tm.rename_congr (Fin.cases rfl (fun _ => rfl)) k

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
private theorem open_underBinder' {R A : Ty α} (s : Shape R) (k : Tm Empty Φ (n + 1)) :
    (k.underBinder).bsubst
        (Tm.upSub (Fin.cases (s.symbol Δ).term (fun i => .bv ((s.weaken Δ).toFun i)))) =
      k.rename ((s.weaken Δ).up A).toFun := by
  rw [Tm.underBinder, Tm.bsubst_rename, ← Tm.bsubst_bv_eq_rename]
  apply Tm.bsubst_congr
  intro i
  refine Fin.cases rfl (fun j => ?_) i
  rfl

private theorem rename_assignment {m n' : Nat} {β : BoundCtx (Ty α) m}
    {Δ' : BoundCtx (Ty α) n'} (ρ : FAssign Φ pe β Δ) (w : BoundCtx.Renaming Δ Δ')
    (t : Tm Empty Φ m) : (t.bsubst ρ.terms).rename w.toFun = t.bsubst (renameAssign ρ w).terms := by
  rw [Tm.rename_bsubst, renameAssign_terms]

private theorem rename_assignment_up {m n' : Nat} {β : BoundCtx (Ty α) m}
    {Δ' : BoundCtx (Ty α) n'} (ρ : FAssign Φ pe β Δ) (w : BoundCtx.Renaming Δ Δ')
    (k : Tm Empty Φ (m + 1)) :
    (k.bsubst (Tm.upSub ρ.terms)).rename (Tm.up w.toFun) =
      k.bsubst (Tm.upSub (renameAssign ρ w).terms) := by
  rw [rename_upSub, renameAssign_terms]

private theorem rename_assignment_up_up {m n' : Nat} {β : BoundCtx (Ty α) m}
    {Δ' : BoundCtx (Ty α) n'} (ρ : FAssign Φ pe β Δ) (w : BoundCtx.Renaming Δ Δ')
    (k : Tm Empty Φ (m + 2)) :
    (k.bsubst (Tm.upSub (Tm.upSub ρ.terms))).rename (Tm.up (Tm.up w.toFun)) =
      k.bsubst (Tm.upSub (Tm.upSub (renameAssign ρ w).terms)) := by
  rw [rename_upSub]
  have inner : (fun i => (Tm.upSub ρ.terms i).rename (Tm.up w.toFun)) =
      Tm.upSub (fun i => (ρ.terms i).rename w.toFun) := by
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    exact Tm.rename_lift w.toFun _
  rw [inner, renameAssign_terms]

end Rename

section Heads

private theorem prepend_eq {A : Ty α} {t u : Tm Empty Φ n}
    (eq : AbortEquiv pe Γ₀ Δ t u A) (hu : PNormalizes Φ pe Δ A u) : PNormalizes Φ pe Δ A t := by
  obtain ⟨v, h, replay⟩ := hu
  exact ⟨v, h, eq.trans replay⟩

private theorem normal_value {A : Ty α} (a : Free Φ pe Δ A) : PNormalizes Φ pe Δ A a.term :=
  ⟨_, .ret a, Refinement.refl (free_typed a)⟩

theorem bind_replay_at {A B : Ty α} {t : Tm Empty Φ n} {k : Tm Empty Φ (n + 1)}
    (p : PHead Φ pe Δ A t) (dk : HasType Φ Γ₀ (Δ.snoc A) k B)
    (cont : ∀ {m : Nat} (Δ' : BoundCtx (Ty α) m) (w : BoundCtx.Renaming Δ Δ')
      (x : Free Φ pe Δ' A),
      PNormalizes Φ pe Δ' B (Tm.instantiate (k.rename (w.up A).toFun) x.term)) :
    PNormalizes Φ pe Δ B (.let₁ t k) := by
  induction p generalizing B with
  | @ret n Δ A v =>
    have c := cont Δ (BoundCtx.Renaming.id Δ) v
    rw [rename_up_id] at c
    exact prepend_eq (.equiv (Equiv.letBeta (free_pure v) (free_typed v) dk)) c
  | @request n Δ A f hf arg body typed next heads replay ih =>
    have finish (s : Shape (instrTrg (τ := Ty α) f)) :
        PNormalizes Φ pe (s.extend Δ).2 B (s.open Δ (.let₁ body k.underBinder)) := by
      change PNormalizes Φ pe (s.extend Δ).2 B (.let₁ (s.open Δ body)
        (k.underBinder.bsubst (Tm.upSub (Fin.cases (s.symbol Δ).term
          (fun i => .bv ((s.weaken Δ).toFun i))))))
      rw [open_underBinder']
      refine prepend_eq (.let₁ (replay s) (Refinement.refl (dk.rename ((s.weaken Δ).up A)))) ?_
      apply ih s (dk.rename ((s.weaken Δ).up A))
      intro m Δ' w x
      rw [rename_up_comp]
      exact cont Δ' ((s.weaken Δ).comp w) x
    choose next' heads' replay' using finish
    obtain ⟨weakened⟩ := Derivation.ofHasType (dk.underBinder (X := instrTrg (τ := Ty α) f))
    exact ⟨_, .request f hf arg (.let₁ typed weakened) next' heads' replay',
      .equiv (Equiv.bindLet (.op (free_typed arg)) typed.toHasType dk)⟩

/-- An effectful call on a symbolic argument is a request head. -/
private theorem request_head (f : Φ) (hf : ¬ IsPure pe f)
    (a : Free Φ pe Δ (instrSrc (τ := Ty α) f)) :
    PNormalizes Φ pe Δ (instrTrg (τ := Ty α) f) (.op f a.term) :=
  ⟨_, .request f hf a (.bv (ι := 0)) (fun s => (Free.ofSymbol (s.symbol Δ)).term)
    (fun s => .ret (Free.ofSymbol (s.symbol Δ)))
    (fun s => by
      rw [ofSymbol_term]
      exact Refinement.refl (symbol_typed (s.symbol Δ))),
    .equiv (Equiv.letEta (.op (free_typed a))).symm⟩

/-- A declared-pure call on a symbolic argument is an application node. -/
private theorem pure_head (hpa : PureProduct (α := α) (Φ := Φ) pe) (f : Φ) (hf : IsPure pe f)
    (a : Free Φ pe Δ (instrSrc (τ := Ty α) f)) :
    PNormalizes Φ pe Δ (instrTrg (τ := Ty α) f) (.op f a.term) :=
  ⟨_, .ret (Free.call f hf (hpa f hf) a),
    .equiv (SplitProofs.call_equiv f hf (hpa f hf) a (free_pure a) (free_typed a))⟩

private theorem normalize_pair {A B : Ty α} {l r : Tm Empty Φ n}
    (left : PHead Φ pe Δ A l) (hr : HasType Φ Γ₀ Δ r B)
    (right : ∀ {m : Nat} (Δ' : BoundCtx (Ty α) m) (w : BoundCtx.Renaming Δ Δ'),
      PNormalizes Φ pe Δ' B (r.rename w.toFun)) :
    PNormalizes Φ pe Δ (.product A B) (.pair l r) := by
  have hl := left.typing.toHasType
  have pairVars : HasType Φ Γ₀ ((Δ.snoc A).snoc B) (.pair (.bv 1) (.bv 0)) (.product A B) :=
    .pair .bv .bv
  apply prepend_eq (.equiv ((Equiv.pairEta (pureEff := pe) (.pair hl hr)).symm.trans
    (Equiv.pairBeta hl hr pairVars)))
  apply bind_replay_at left (.let₁ hr.lift pairVars)
  intro m Δ' w a
  change PNormalizes Φ pe Δ' (.product A B)
    (.let₁ (Tm.instantiate ((r.lift).rename (Tm.up w.toFun)) a.term) (.pair a.term.lift (.bv 0)))
  rw [Tm.rename_lift, open_lift]
  obtain ⟨u, p, hu⟩ := right Δ' w
  have body : HasType Φ Γ₀ (Δ'.snoc B) (.pair a.term.lift (.bv 0)) (.product A B) :=
    .pair (free_typed a).lift .bv
  apply prepend_eq (.let₁ hu (Refinement.refl body))
  apply bind_replay_at p body
  intro k Δ'' w' b
  change PNormalizes Φ pe Δ'' (.product A B)
    (.pair (Tm.instantiate (a.term.lift.rename (Tm.up w'.toFun)) b.term) b.term)
  rw [Tm.rename_lift, open_lift, ← Free.rename_term]
  exact normal_value (.pair (a.rename w') b)

private theorem normalize_inl {A B : Ty α} {t : Tm Empty Φ n}
    (p : PHead Φ pe Δ A t) : PNormalizes Φ pe Δ (.coprod A B) (.inl t) := by
  have l : HasType Φ Γ₀ (Δ.snoc A) (.inl (.bv 0)) (.coprod A B) := .inl .bv
  have r : HasType Φ Γ₀ (Δ.snoc B) (.inr (.bv 0)) (.coprod A B) := .inr .bv
  have inj : HasType Φ Γ₀ Δ (.inl t) (.coprod A B) := .inl p.typing.toHasType
  apply prepend_eq (.equiv ((Equiv.caseEta (pureEff := pe) inj).symm.trans
    (Equiv.caseBetaL p.typing.toHasType l r)))
  apply bind_replay_at p l
  intro m Δ' w x
  exact normal_value (.inl x)

private theorem normalize_inr {A B : Ty α} {t : Tm Empty Φ n}
    (p : PHead Φ pe Δ B t) : PNormalizes Φ pe Δ (.coprod A B) (.inr t) := by
  have l : HasType Φ Γ₀ (Δ.snoc A) (.inl (.bv 0)) (.coprod A B) := .inl .bv
  have r : HasType Φ Γ₀ (Δ.snoc B) (.inr (.bv 0)) (.coprod A B) := .inr .bv
  have inj : HasType Φ Γ₀ Δ (.inr t) (.coprod A B) := .inr p.typing.toHasType
  apply prepend_eq (.equiv ((Equiv.caseEta (pureEff := pe) inj).symm.trans
    (Equiv.caseBetaR p.typing.toHasType l r)))
  apply bind_replay_at p r
  intro m Δ' w x
  exact normal_value (.inr x)

/-- Every term under a symbolic assignment replays to a head. Declared-pure
calls become application nodes and effectful calls become requests. -/
theorem pnormalize (hpa : PureProduct (α := α) (Φ := Φ) pe) {m : Nat} {β : BoundCtx (Ty α) m}
    {t : Tm Empty Φ m} {A : Ty α} (d : Derivation Φ Γ₀ β t A) (ρ : FAssign Φ pe β Δ) :
    PNormalizes Φ pe Δ A (t.bsubst ρ.terms) := by
  induction d generalizing n with
  | @fv _ _ x _ _ => exact x.elim
  | bv => exact normal_value (ρ _)
  | unit => exact normal_value .unit
  | @op _ _ f t arg ih =>
    obtain ⟨u, p, hu⟩ := ih ρ
    apply prepend_eq (.op hu)
    apply prepend_eq (.equiv (Stop.Pure.PureProofs.split_argument f p.typing.toHasType))
    apply bind_replay_at p (HasType.op (f := f) (HasType.bv (ι := 0)))
    intro k Δ' w x
    by_cases hf : IsPure pe f
    · exact pure_head hpa f hf x
    · exact request_head f hf x
  | @let₁ _ _ t k A B a b iha ihb =>
    obtain ⟨u, p, hu⟩ := iha ρ
    have body : HasType Φ Γ₀ (Δ.snoc A) (k.bsubst (Tm.upSub ρ.terms)) B :=
      b.toHasType.bsubst ((fassign_typed ρ).up A)
    apply prepend_eq (.let₁ hu (Refinement.refl body))
    apply bind_replay_at p body
    intro n' Δ' w x
    change PNormalizes Φ pe Δ' B (Tm.instantiate
      ((k.bsubst (Tm.upSub ρ.terms)).rename (Tm.up w.toFun)) x.term)
    rw [rename_assignment_up, PureAtomProofs.FAssign.instantiate]
    exact ihb ((renameAssign ρ w).snoc x)
  | @let₂ _ _ t k A B D a b iha ihb =>
    obtain ⟨u, p, hu⟩ := iha ρ
    let body := k.bsubst (Tm.upSub (Tm.upSub ρ.terms))
    have hb : HasType Φ Γ₀ ((Δ.snoc A).snoc B) body D :=
      b.toHasType.bsubst (((fassign_typed ρ).up A).up B)
    apply prepend_eq ((Refinement.let₂ hu (Refinement.refl hb)).trans
      (.equiv (Equiv.bindPair p.typing.toHasType hb)))
    apply bind_replay_at p (HasType.let₂ .bv hb.underTwoBinders)
    intro n' Δ' w x
    rw [PureAtomProofs.Free.eq_pair x]
    let ρ' := renameAssign ρ w
    change PNormalizes Φ pe Δ' D (.let₂ (.pair x.unpair.1.term x.unpair.2.term)
      ((body.underTwoBinders.rename (Tm.up (Tm.up (Tm.up w.toFun)))).bsubst
        (Tm.upSub (Tm.upSub (Fin.cases (Tm.pair x.unpair.1.term x.unpair.2.term)
          (fun i => .bv i))))))
    rw [Tm.rename_underTwoBinders, rename_assignment_up_up, open_underTwoBinders]
    exact prepend_eq (.equiv (replay_pair ρ' x.unpair.1 x.unpair.2 b.toHasType))
      (ihb ((ρ'.snoc x.unpair.1).snoc x.unpair.2))
  | pair a b iha ihb =>
    obtain ⟨u, left, hu⟩ := iha ρ
    exact prepend_eq (.pair hu (Refinement.refl (b.toHasType.bsubst (fassign_typed ρ))))
      (normalize_pair left (b.toHasType.bsubst (fassign_typed ρ)) (fun Δ' w => by
        rw [rename_assignment]
        exact ihb (renameAssign ρ w)))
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
    have hl : HasType Φ Γ₀ (Δ.snoc A) l' D := dl.toHasType.bsubst ((fassign_typed ρ).up A)
    have hr : HasType Φ Γ₀ (Δ.snoc B) r' D := dr.toHasType.bsubst ((fassign_typed ρ).up B)
    apply prepend_eq ((Refinement.case hu (Refinement.refl hl) (Refinement.refl hr)).trans
      (.equiv (Equiv.bindCase p.typing.toHasType hl hr)))
    apply bind_replay_at p (HasType.case .bv hl.underBinder hr.underBinder)
    intro n' Δ' w x
    let ρ' := renameAssign ρ w
    have hl' : HasType Φ Γ₀ (Δ'.snoc A) (l.bsubst (Tm.upSub ρ'.terms)) D :=
      dl.toHasType.bsubst ((fassign_typed ρ').up A)
    have hr' : HasType Φ Γ₀ (Δ'.snoc B) (r.bsubst (Tm.upSub ρ'.terms)) D :=
      dr.toHasType.bsubst ((fassign_typed ρ').up B)
    change PNormalizes Φ pe Δ' D (.case x.term
      ((l'.underBinder.rename (Tm.up (Tm.up w.toFun))).bsubst
        (Tm.upSub (Fin.cases x.term (fun i => .bv i))))
      ((r'.underBinder.rename (Tm.up (Tm.up w.toFun))).bsubst
        (Tm.upSub (Fin.cases x.term (fun i => .bv i)))))
    rw [Tm.rename_underBinder, Tm.rename_underBinder, rename_assignment_up, rename_assignment_up,
      open_underBinder, open_underBinder]
    rcases PureAtomProofs.Free.coprod_cases x with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · have beta := Equiv.letBeta (free_pure a) (free_typed a) hl'
      rw [PureAtomProofs.FAssign.instantiate] at beta
      exact prepend_eq (.equiv ((Equiv.caseBetaL (free_typed a) hl' hr').trans beta))
        (ihl (ρ'.snoc a))
    · have beta := Equiv.letBeta (free_pure b) (free_typed b) hr'
      rw [PureAtomProofs.FAssign.instantiate] at beta
      exact prepend_eq (.equiv ((Equiv.caseBetaR (free_typed b) hl' hr').trans beta))
        (ihr (ρ'.snoc b))
  | @abort _ _ t C a ih =>
    obtain ⟨u, p, hu⟩ := ih ρ
    have hp := p.typing.toHasType
    apply prepend_eq ((Refinement.abort hu).trans (LocallyNameless.AbortEquiv.sequence hp))
    apply bind_replay_at p (HasType.abort .bv)
    intro n' Δ' w x
    exact x.emptyElim

end Heads

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.MixedProofs
