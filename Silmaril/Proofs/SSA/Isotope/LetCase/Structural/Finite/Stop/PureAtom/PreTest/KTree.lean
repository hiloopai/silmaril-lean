module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.KTree.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.BTreeOpen

/-! # Proofs: tests keyed by symbolic atoms

**Insertion and pruning** (derivable, no runs):
- `key_insert`: any term is a case on `test(e)` with itself in both branches;
- `test_prune`: below `test(e)`, every test keyed by the same `e` resolves to
  the branch. The test call is abstracted into the variable bound to it
  (`absK`, backwards let beta on the pure `test(e)`), the variable is
  case-split (`Sum.case_known`), and the resolved tests are reduced by case and
  let beta (`absK_known`);
- `split_equivK`: insertion followed by pruning.

**Semantics**: a test answers from the code of its key (`trun_testK`); pruning
by a key is exact wherever the model answers `b` at the key's code
(`trun_prune`, at **every** valuation); a tree whose keys avoid a code is
indifferent to the answer there (`trun_update`).

**Readback** is in `KTreeRead` (`kbread`, `ktree_read`).
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestProofs

open LocallyNameless (Derivation Equiv HasType Pure Refinement Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open LetIter.Semantics.Categorical.Ordered (OrderedLocallySmallValidity)
open PreProd (PrSig PTy)
open PreTest

set_option backward.isDefEq.respectTransparency false

variable {α : Type} {K : Type} {G : Type} {gsrc : G → Ty α} {gtrg : G → PTy α} {P : K → Type}
  {src trg : K → Ty α} {a₀ : α}

local notation "Σ'" => TSig G gsrc gtrg K P src trg a₀
local notation "KT" => KTree G gsrc gtrg K P src trg a₀

/-! ## Symbolic atoms are pure -/

theorem proj_pureT {n : Nat} {T : Ty α} {a : α} (p : LeafPath T a) {t : Tm Empty Σ' n}
    (ht : Pure TEff.pure t) : Pure TEff.pure (projTerm p t) := by
  induction p generalizing t with
  | here => exact ht
  | fst p ih => exact ih (.let₂ ht .bv)
  | snd p ih => exact ih (.let₂ ht .bv)

/-- A symbolic value, generator applications included, is pure at
`TEff.pure`. -/
theorem free_pureT {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} (v : Free Σ' false Γ A) :
    Pure TEff.pure (v.term : Tm Empty Σ' n) := by
  induction v with
  | var => exact .bv
  | unit => exact .unit
  | pair _ _ iha ihb => exact .pair iha ihb
  | inl _ ih => exact .inl ih
  | inr _ ih => exact .inr ih
  | app f hf prod a p x ih =>
    rcases f with g | ⟨k, q⟩
    · exact proj_pureT p (.op rfl ih)
    · cases hf

section Syntax

variable {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α}

theorem keyTest_typed (e : Free Σ' false Γ (.base a₀)) :
    HasType Σ' Γ₀ Γ (.op (TSig.test : Σ') e.term) Bit :=
  .op (f := (TSig.test : Σ')) e.derivation.toHasType

theorem keyTest_pure (e : Free Σ' false Γ (.base a₀)) :
    Pure TEff.pure (Tm.op (ν := Empty) (TSig.test : Σ') e.term) :=
  .op rfl (free_pureT e)

/-- **Key insertion**: a term is a case on `test(e)` with itself in both
branches, derivably. -/
theorem key_insert (e : Free Σ' false Γ (.base a₀)) {M : Tm Empty Σ' n}
    (hM : HasType Σ' Γ₀ Γ M A) :
    Equiv TEff.pure Γ₀ Γ M (.case (.op TSig.test e.term) M.lift M.lift) A := by
  have hs := keyTest_typed e
  have hps := keyTest_pure e
  have hl : HasType Σ' Γ₀ (Γ.snoc .unit) M.lift A := hM.lift
  have bc := Equiv.bindCase (pureEff := TEff.pure) hs hl hl
  have hF : HasType Σ' Γ₀ (Γ.snoc Bit) M.lift A := hM.lift
  have sp := Stop.Pure.PureProofs.equiv_of_allTrue (pe := TEff.pure) (split_slot hF)
  rw [spec_lift, spec_lift] at sp
  have beta := Equiv.letBeta hps hs hF
  rw [PreFinProofs.lift_instantiate] at beta
  exact beta.symm.trans ((Equiv.let₁ (.refl hs) sp).trans bc.symm)

theorem lift_bsubst_up {m k : Nat} (X : Tm Empty Σ' m) (σ : Fin m → Tm Empty Σ' k) :
    X.lift.bsubst (Tm.upSub σ) = (X.bsubst σ).lift := by
  rw [Tm.lift, Tm.bsubst_rename, Tm.lift, Tm.rename_bsubst]
  rfl

end Syntax

/-! ## Substitutions through shape eliminations -/

section ElimSub

/-- Lift a substitution through a shape's elimination binders. -/
@[expose] def elimSub : {R : Ty α} → (s : Shape R) → {m m' : Nat} → {Δ : BoundCtx (Ty α) m} →
    {Δ' : BoundCtx (Ty α) m'} → (Fin m → Tm Empty Σ' m') →
    Fin (s.elimCtx Δ).1 → Tm Empty Σ' (s.elimCtx Δ').1
  | _, .atom _, _, _, _, _, θ => θ
  | _, .unit, _, _, _, _, θ => θ
  | _, @Shape.inl _ A _ s, _, _, Δ, Δ', θ => elimSub s (Δ := Δ.snoc A) (Δ' := Δ'.snoc A) (Tm.upSub θ)
  | _, @Shape.inr _ _ B s, _, _, Δ, Δ', θ => elimSub s (Δ := Δ.snoc B) (Δ' := Δ'.snoc B) (Tm.upSub θ)
  | _, @Shape.pair _ A B s₁ s₂, _, _, Δ, Δ', θ =>
    elimSub s₁ (Δ := (s₂.elimCtx ((Δ.snoc A).snoc B)).2) (Δ' := (s₂.elimCtx ((Δ'.snoc A).snoc B)).2)
      (elimSub s₂ (Δ := (Δ.snoc A).snoc B) (Δ' := (Δ'.snoc A).snoc B) (Tm.upSub (Tm.upSub θ)))

theorem elimSub_wk {R : Ty α} (s : Shape R) : ∀ {m m' : Nat} {Δ : BoundCtx (Ty α) m}
    {Δ' : BoundCtx (Ty α) m'} (θ : Fin m → Tm Empty Σ' m') (j : Fin m),
    elimSub s (Δ := Δ) (Δ' := Δ') θ ((s.elimWk Δ).toFun j) = (θ j).rename (s.elimWk Δ').toFun := by
  induction s with
  | atom => intro _ _ _ _ θ j; exact (Tm.rename_id _).symm
  | unit => intro _ _ _ _ θ j; exact (Tm.rename_id _).symm
  | inl s ih =>
    intro _ _ _ _ θ j
    refine (ih _ j.succ).trans ?_
    change (Tm.lift (θ j)).rename _ = _
    rw [Tm.lift, Tm.rename_comp]
    rfl
  | inr s ih =>
    intro _ _ _ _ θ j
    refine (ih _ j.succ).trans ?_
    change (Tm.lift (θ j)).rename _ = _
    rw [Tm.lift, Tm.rename_comp]
    rfl
  | pair s₁ s₂ ih₁ ih₂ =>
    intro _ _ _ _ θ j
    change elimSub s₁ (elimSub s₂ (Tm.upSub (Tm.upSub θ)))
      ((s₁.elimWk _).toFun ((s₂.elimWk _).toFun j.succ.succ)) = _
    rw [ih₁, ih₂]
    change ((Tm.lift (Tm.lift (θ j))).rename _).rename _ = _
    rw [Tm.lift, Tm.lift, Tm.rename_comp, Tm.rename_comp, Tm.rename_comp]
    rfl

theorem elimSub_bv {R : Ty α} (s : Shape R) : ∀ {m : Nat} {Δ : BoundCtx (Ty α) m}
    (θ : Fin m → Tm Empty Σ' m), (∀ j, θ j = .bv j) →
    ∀ x, elimSub s (Δ := Δ) (Δ' := Δ) θ x = .bv x := by
  have up : ∀ {m : Nat} (θ : Fin m → Tm Empty Σ' m), (∀ j, θ j = .bv j) →
      ∀ j, Tm.upSub θ j = .bv j := fun θ h j => by
    cases j using Fin.cases with
    | zero => rfl
    | succ j => exact (congrArg Tm.lift (h j)).trans rfl
  induction s with
  | atom => intro _ _ θ h x; exact h x
  | unit => intro _ _ θ h x; exact h x
  | inl s ih => intro _ _ θ h x; exact ih _ (up θ h) x
  | inr s ih => intro _ _ θ h x; exact ih _ (up θ h) x
  | pair s₁ s₂ ih₁ ih₂ =>
    intro _ _ θ h x
    exact ih₁ _ (ih₂ _ (up _ (up θ h))) x

/-- Two substitutions that agree along two renamings and on the scrutinee agree
along the shape's eliminations of the renamings. -/
theorem elimSub_elimRen {R : Ty α} (s : Shape R) : ∀ {n m₁ m₂ k : Nat} {Γ' : BoundCtx (Ty α) n}
    {Δ₁ : BoundCtx (Ty α) m₁} {Δ₂ : BoundCtx (Ty α) m₂} {Δ' : BoundCtx (Ty α) k}
    (r₁ : BoundCtx.Renaming Γ' Δ₁) (r₂ : BoundCtx.Renaming Γ' Δ₂) (i₁ : Fin m₁) (hi₁ : Δ₁.get i₁ = R)
    (i₂ : Fin m₂) (hi₂ : Δ₂.get i₂ = R) (θ₁ : Fin m₁ → Tm Empty Σ' k) (θ₂ : Fin m₂ → Tm Empty Σ' k),
    (∀ j, θ₁ (r₁.toFun j) = θ₂ (r₂.toFun j)) → θ₁ i₁ = θ₂ i₂ →
    ∀ x, elimSub s (Δ := Δ₁) (Δ' := Δ') θ₁ ((s.elimRen r₁ i₁ hi₁).toFun x) =
      elimSub s (Δ := Δ₂) (Δ' := Δ') θ₂ ((s.elimRen r₂ i₂ hi₂).toFun x) := by
  induction s with
  | atom a =>
    intro _ _ _ _ _ _ _ _ r₁ r₂ i₁ hi₁ i₂ hi₂ θ₁ θ₂ hr hi x
    cases x using Fin.cases with
    | zero => exact hi
    | succ j => exact hr j
  | unit =>
    intro _ _ _ _ _ _ _ _ r₁ r₂ i₁ hi₁ i₂ hi₂ θ₁ θ₂ hr hi x
    exact hr x
  | @inl A B s ih =>
    intro _ _ _ _ _ Δ₁ Δ₂ _ r₁ r₂ i₁ hi₁ i₂ hi₂ θ₁ θ₂ hr hi x
    exact ih (r₁.comp (BoundCtx.Renaming.succ Δ₁ A)) (r₂.comp (BoundCtx.Renaming.succ Δ₂ A)) 0 rfl 0 rfl
      (Tm.upSub θ₁) (Tm.upSub θ₂) (fun j => congrArg Tm.lift (hr j)) rfl x
  | @inr A B s ih =>
    intro _ _ _ _ _ Δ₁ Δ₂ _ r₁ r₂ i₁ hi₁ i₂ hi₂ θ₁ θ₂ hr hi x
    exact ih (r₁.comp (BoundCtx.Renaming.succ Δ₁ B)) (r₂.comp (BoundCtx.Renaming.succ Δ₂ B)) 0 rfl 0 rfl
      (Tm.upSub θ₁) (Tm.upSub θ₂) (fun j => congrArg Tm.lift (hr j)) rfl x
  | @pair A B s₁ s₂ ih₁ ih₂ =>
    intro _ _ _ _ _ Δ₁ Δ₂ Δ' r₁ r₂ i₁ hi₁ i₂ hi₂ θ₁ θ₂ hr hi x
    refine ih₁ (s₂.elimRen ((r₁.comp (BoundCtx.Renaming.succ Δ₁ A)).comp
        (BoundCtx.Renaming.succ (Δ₁.snoc A) B)) 0 rfl)
      (s₂.elimRen ((r₂.comp (BoundCtx.Renaming.succ Δ₂ A)).comp
        (BoundCtx.Renaming.succ (Δ₂.snoc A) B)) 0 rfl)
      (pairFst s₂ Δ₁) (pairFst_typed s₂ Δ₁) (pairFst s₂ Δ₂) (pairFst_typed s₂ Δ₂) _ _
      (ih₂ _ _ 0 rfl 0 rfl (Tm.upSub (Tm.upSub θ₁)) (Tm.upSub (Tm.upSub θ₂))
        (fun j => congrArg Tm.lift (congrArg Tm.lift (hr j))) rfl) ?_ x
    change elimSub s₂ _ ((s₂.elimWk _).toFun 1) = elimSub s₂ _ ((s₂.elimWk _).toFun 1)
    rw [elimSub_wk, elimSub_wk]
    rfl

theorem elimSub_typed {R : Ty α} (s : Shape R) : ∀ {m m' : Nat} {Δ : BoundCtx (Ty α) m}
    {Δ' : BoundCtx (Ty α) m'} {θ : Fin m → Tm Empty Σ' m'},
    (∀ j, HasType Σ' Γ₀ Δ' (θ j) (Δ.get j)) →
    ∀ x, HasType Σ' Γ₀ (s.elimCtx Δ').2 (elimSub s (Δ := Δ) (Δ' := Δ') θ x) ((s.elimCtx Δ).2.get x) := by
  induction s with
  | atom => intro _ _ _ _ _ h x; exact h x
  | unit => intro _ _ _ _ _ h x; exact h x
  | @inl A B s ih => intro _ _ _ _ _ h x; exact ih (upSub_typed h A) x
  | @inr A B s ih => intro _ _ _ _ _ h x; exact ih (upSub_typed h B) x
  | @pair A B s₁ s₂ ih₁ ih₂ =>
    intro _ _ _ _ _ h x
    exact ih₁ (ih₂ (upSub_typed (upSub_typed h A) B)) x

/-- **Substituting into a shape elimination** whose scrutinee is sent to a
variable. -/
theorem elimAt_bsubst : ∀ (X : Ty α) {m m' : Nat} {Δ : BoundCtx (Ty α) m}
    {Δ' : BoundCtx (Ty α) m'} (θ : Fin m → Tm Empty Σ' m') (i : Fin m) (j : Fin m'), θ i = .bv j →
    ∀ (k : (s : Shape X) → Tm Empty Σ' (s.elimCtx Δ).1),
    (elimAt X Δ i k).bsubst θ = elimAt X Δ' j (fun s => (k s).bsubst (elimSub s (Δ := Δ) (Δ' := Δ') θ))
  | .base _, _, _, _, _, _, _, _, _, _ => rfl
  | .unit, _, _, _, _, _, _, _, _, _ => rfl
  | .empty, _, _, _, _, θ, i, j, hθ, _ => by
    change Tm.abort (θ i) = _
    rw [hθ]
    rfl
  | .coprod A B, _, _, Δ, Δ', θ, i, j, hθ, k => by
    change Tm.case (θ i) ((elimAt A (Δ.snoc A) 0 _).bsubst (Tm.upSub θ))
      ((elimAt B (Δ.snoc B) 0 _).bsubst (Tm.upSub θ)) = _
    rw [hθ, elimAt_bsubst A (Δ' := Δ'.snoc A) (Tm.upSub θ) 0 0 rfl,
      elimAt_bsubst B (Δ' := Δ'.snoc B) (Tm.upSub θ) 0 0 rfl]
    rfl
  | .product A B, _, _, Δ, Δ', θ, i, j, hθ, k => by
    change Tm.let₂ (θ i) ((elimAt B ((Δ.snoc A).snoc B) 0 _).bsubst (Tm.upSub (Tm.upSub θ))) = _
    rw [hθ, elimAt_bsubst B (Δ' := (Δ'.snoc A).snoc B) (Tm.upSub (Tm.upSub θ)) 0 0 rfl]
    change Tm.let₂ (.bv j) (elimAt B ((Δ'.snoc A).snoc B) 0 _) =
      Tm.let₂ (.bv j) (elimAt B ((Δ'.snoc A).snoc B) 0 _)
    congr 2
    funext s₂
    rw [elimAt_bsubst A (Δ' := (s₂.elimCtx ((Δ'.snoc A).snoc B)).2) _ (pairFst s₂ Δ) (pairFst s₂ Δ')
      (by rw [elimSub_wk]; rfl)]
    rfl

end ElimSub

/-! ## Abstracting a key's test calls, through requests -/

section Abs

/-- Inside a request body: a continuation's abstraction (variable newest) moved
into the elimination of `Γ, x : Bit, r : R`. -/
def absRen {n : Nat} {Γ : BoundCtx (Ty α) n} {R : Ty α} (s : Shape R) :
    BoundCtx.Renaming (((s.extend Γ).2).snoc Bit) (s.elimCtx ((Γ.snoc Bit).snoc R)).2 where
  toFun := Fin.cases ((s.elimWk ((Γ.snoc Bit).snoc R)).toFun 1)
    (s.elimRen ((BoundCtx.Renaming.succ Γ Bit).comp (BoundCtx.Renaming.succ (Γ.snoc Bit) R)) 0
      rfl).toFun
  typed := fun j => by
    cases j using Fin.cases with
    | zero => exact (s.elimWk ((Γ.snoc Bit).snoc R)).typed 1
    | succ j => exact (s.elimRen _ 0 rfl).typed j

open Classical in
/-- The term of a tree with every test call keyed by `e` replaced by the
newest variable, through requests (where the key is renamed along each
shape's weakening). -/
noncomputable def absK : {n : Nat} → {Γ : BoundCtx (Ty α) n} → {A : Ty α} →
    Free Σ' false Γ (.base a₀) → KT Γ A → Tm Empty Σ' (n + 1)
  | _, _, _, _, .leaf (t := t) _ => t.lift
  | _, _, _, e, .test e' L R =>
    if e' = e then .case (.bv 0) (absK e L).lift (absK e R).lift
    else .case (.op TSig.test e'.term.lift) (absK e L).lift (absK e R).lift
  | _, Γ, _, e, .req k p v next =>
    .let₁ (.op (TSig.eprim k p) v.term.lift) (elimAt (trg k) ((Γ.snoc Bit).snoc (trg k)) 0
      (fun s => (absK (e.rename (s.weaken Γ)) (next s)).rename (absRen s).toFun))

theorem absK_inst : ∀ {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} (e : Free Σ' false Γ (.base a₀))
    (T : KT Γ A), (absK e T).instantiate (.op TSig.test e.term) = T.term
  | _, _, _, _, .leaf _ => PreFinProofs.lift_instantiate _ _
  | _, _, _, e, .test e' L R => by
    have ihL := absK_inst e L
    have ihR := absK_inst e R
    rw [Tm.instantiate] at ihL ihR
    by_cases h : e' = e
    · subst h
      simp only [absK, ite_true]
      change Tm.case (.op TSig.test e'.term) (((absK e' L).lift).bsubst (Tm.upSub _))
        (((absK e' R).lift).bsubst (Tm.upSub _)) = _
      rw [lift_bsubst_up, lift_bsubst_up, ihL, ihR]
      rfl
    · simp only [absK, h, ite_false]
      change Tm.case (.op TSig.test (e'.term.lift.instantiate _))
        (((absK e L).lift).bsubst (Tm.upSub _)) (((absK e R).lift).bsubst (Tm.upSub _)) = _
      rw [lift_bsubst_up, lift_bsubst_up, ihL, ihR, PreFinProofs.lift_instantiate]
      rfl
  | _, Γ, _, e, .req k p v next => by
    simp only [absK]
    rw [Tm.instantiate]
    change Tm.let₁ (.op _ ((v.term.lift).bsubst _))
      ((elimAt (trg k) ((Γ.snoc Bit).snoc (trg k)) 0 _).bsubst (Tm.upSub _)) = _
    rw [elimAt_bsubst (trg k) (Δ' := Γ.snoc (trg k))
      (Tm.upSub (Fin.cases (Tm.op (TSig.test : Σ') e.term) (fun i => Tm.bv i))) 0 0 rfl]
    have hv : (v.term.lift).bsubst (Fin.cases (Tm.op (TSig.test : Σ') e.term) Tm.bv) = v.term := by
      rw [Tm.lift, Tm.bsubst_rename]
      exact Tm.bsubst_id _
    rw [hv]
    change _ = Tm.let₁ _ (elimAt (trg k) (Γ.snoc (trg k)) 0 _)
    congr 2
    funext s
    rw [Tm.bsubst_rename]
    have ih := absK_inst (e.rename (s.weaken Γ)) (next s)
    rw [← ih, Tm.instantiate, Tm.rename_bsubst]
    apply Tm.bsubst_congr
    intro j
    cases j using Fin.cases with
    | zero =>
      change elimSub s _ ((s.elimWk _).toFun 1) = _
      rw [elimSub_wk]
      change ((Tm.op (TSig.test : Σ') e.term).lift).rename _ =
        (Tm.op (TSig.test : Σ') (e.rename (s.weaken Γ)).term).rename _
      rw [MixedProofs.Free.rename_term, Tm.lift, Tm.rename_comp]
      change Tm.op TSig.test (e.term.rename _) =
        Tm.op TSig.test ((e.term.rename (s.weaken Γ).toFun).rename (BTree.contRen s).toFun)
      rw [Tm.rename_comp]
      congr 1
      apply Tm.rename_congr
      intro i
      exact (elimRen_weaken s (BoundCtx.Renaming.succ Γ (trg k)) 0 rfl i).symm
    | succ x =>
      change elimSub s (Δ := (Γ.snoc Bit).snoc (trg k)) (Δ' := Γ.snoc (trg k))
        (Tm.upSub (Fin.cases (Tm.op (TSig.test : Σ') e.term) Tm.bv))
        ((s.elimRen _ 0 rfl).toFun x) = Tm.bv ((BTree.contRen s).toFun x)
      exact (elimSub_elimRen s (Δ' := Γ.snoc (trg k))
        ((BoundCtx.Renaming.succ Γ Bit).comp (BoundCtx.Renaming.succ (Γ.snoc Bit) (trg k)))
        (BoundCtx.Renaming.succ Γ (trg k)) 0 rfl 0 rfl
        (Tm.upSub (Fin.cases (Tm.op (TSig.test : Σ') e.term) Tm.bv)) Tm.bv (fun j => rfl) rfl x).trans
        (elimSub_bv s _ (fun _ => rfl) _)

theorem absK_typed : ∀ {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} (e : Free Σ' false Γ (.base a₀))
    (T : KT Γ A), HasType Σ' Γ₀ (Γ.snoc Bit) (absK e T) A
  | _, _, _, _, .leaf d => d.toHasType.lift
  | _, _, _, e, .test e' L R => by
    by_cases h : e' = e
    · simp only [absK, h, ite_true]
      exact .case (A := .unit) (B := .unit) .bv (absK_typed e L).lift (absK_typed e R).lift
    · simp only [absK, h, ite_false]
      exact .case (.op (f := (TSig.test : Σ')) e'.derivation.toHasType.lift)
        (absK_typed e L).lift (absK_typed e R).lift
  | _, Γ, _, e, .req k p v next => by
    simp only [absK]
    exact .let₁ (.op (f := (TSig.eprim k p : Σ')) v.derivation.toHasType.lift)
      (elimAt_hasType (trg k) _ 0 rfl (fun s =>
        (absK_typed (e.rename (s.weaken Γ)) (next s)).rename (absRen s)))

/-- **Resolving the abstracted tests at a known answer** is pruning, derivably,
through requests. -/
theorem absK_known (b : Bool) : ∀ {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α}
    (e : Free Σ' false Γ (.base a₀)) (T : KT Γ A) {m : Nat}
    {Δ : BoundCtx (Ty α) m} (τ : Fin n → Tm Empty Σ' m), (∀ i, HasType Σ' Γ₀ Δ (τ i) (Γ.get i)) →
    ∀ {V : Tm Empty Σ' m}, HasType Σ' Γ₀ Δ V .unit → Pure TEff.pure V →
    Equiv TEff.pure Γ₀ Δ ((absK e T).bsubst (Fin.cases (injB b V) τ))
      ((T.prune e b).term.bsubst τ) A
  | _, _, _, _, .leaf d, _, _, τ, hτ, _, _, _ => by
    change Equiv _ _ _ ((Tm.lift _).bsubst _) _ _
    rw [Tm.lift, Tm.bsubst_rename]
    exact .refl (d.toHasType.bsubst hτ)
  | _, Γ, _, e, .test e' L R, m, Δ, τ, hτ, V, hV, hVp => by
    have hθ : ∀ j, HasType Σ' Γ₀ Δ (Fin.cases (injB b V) τ j) ((Γ.snoc Bit).get j) := fun j => by
      cases j using Fin.cases with
      | zero => cases b
                · exact .inr hV
                · exact .inl hV
      | succ i => exact hτ i
    have hL' := ((absK_typed e L).bsubst hθ).lift (B := .unit)
    have hR' := ((absK_typed e R).bsubst hθ).lift (B := .unit)
    by_cases h : e' = e
    · subst h
      simp only [absK, ite_true]
      change Equiv _ _ _ (Tm.case (injB b V) (((absK e' L).lift).bsubst (Tm.upSub _))
        (((absK e' R).lift).bsubst (Tm.upSub _))) _ _
      rw [lift_bsubst_up, lift_bsubst_up]
      cases b with
      | true =>
        have hp : (KTree.test e' L R).prune e' true = L.prune e' true := by simp [KTree.prune]
        rw [hp]
        have e1 := Equiv.caseBetaL (pureEff := TEff.pure) hV hL' hR'
        have e2 := Equiv.letBeta hVp hV hL'
        rw [PreFinProofs.lift_instantiate] at e2
        exact e1.trans (e2.trans (absK_known true e' L τ hτ hV hVp))
      | false =>
        have hp : (KTree.test e' L R).prune e' false = R.prune e' false := by simp [KTree.prune]
        rw [hp]
        have e1 := Equiv.caseBetaR (pureEff := TEff.pure) hV hL' hR'
        have e2 := Equiv.letBeta hVp hV hR'
        rw [PreFinProofs.lift_instantiate] at e2
        exact e1.trans (e2.trans (absK_known false e' R τ hτ hV hVp))
    · simp only [absK, h, ite_false]
      have hp : (KTree.test e' L R).prune e b = .test e' (L.prune e b) (R.prune e b) := by
        simp [KTree.prune, h]
      rw [hp]
      change Equiv _ _ _ (Tm.case (.op TSig.test ((e'.term.lift).bsubst _))
        (((absK e L).lift).bsubst (Tm.upSub _)) (((absK e R).lift).bsubst (Tm.upSub _)))
        (Tm.case (.op TSig.test (e'.term.bsubst τ))
          (((L.prune e b).term.lift).bsubst (Tm.upSub τ))
          (((R.prune e b).term.lift).bsubst (Tm.upSub τ))) _
      rw [lift_bsubst_up, lift_bsubst_up, lift_bsubst_up, lift_bsubst_up, Tm.lift, Tm.bsubst_rename]
      have ht : HasType Σ' Γ₀ Δ (.op (TSig.test : Σ') (e'.term.bsubst τ)) Bit :=
        .op (f := (TSig.test : Σ')) (e'.derivation.toHasType.bsubst hτ)
      exact Equiv.case (.refl ht)
        ((absK_known b e L τ hτ hV hVp).rename (BoundCtx.Renaming.succ Δ .unit))
        ((absK_known b e R τ hτ hV hVp).rename (BoundCtx.Renaming.succ Δ .unit))
  | _, Γ, A, e, .req k p v next, m, Δ, τ, hτ, V, hV, hVp => by
    simp only [absK, KTree.prune]
    change Equiv _ _ _ (Tm.let₁ (.op _ ((v.term.lift).bsubst _))
      ((elimAt (trg k) ((Γ.snoc Bit).snoc (trg k)) 0 _).bsubst (Tm.upSub _)))
      (Tm.let₁ (.op _ (v.term.bsubst τ))
        ((elimAt (trg k) (Γ.snoc (trg k)) 0 _).bsubst (Tm.upSub τ))) _
    rw [elimAt_bsubst (trg k) (Δ' := Δ.snoc (trg k)) (Tm.upSub (Fin.cases (injB b V) τ)) 0 0 rfl,
      elimAt_bsubst (trg k) (Δ' := Δ.snoc (trg k)) (Tm.upSub τ) 0 0 rfl]
    have hv : (v.term.lift).bsubst (Fin.cases (injB b V) τ) = v.term.bsubst τ := by
      rw [Tm.lift, Tm.bsubst_rename]
      rfl
    rw [hv]
    have hvt := HasType.op (Φ := Σ') (Γ := Γ₀) (f := (TSig.eprim k p : Σ'))
      (v.derivation.toHasType.bsubst hτ)
    refine Equiv.let₁ (.refl hvt) (elimAt_equiv (trg k) (Δ.snoc (trg k)) 0 rfl (fun s => ?_))
    rw [Tm.bsubst_rename, Tm.bsubst_rename]
    let τs : Fin (s.extend Γ).1 → Tm Empty Σ' (s.elimCtx (Δ.snoc (trg k))).1 :=
      fun i => elimSub s (Δ := Γ.snoc (trg k)) (Δ' := Δ.snoc (trg k)) (Tm.upSub τ)
        ((BTree.contRen s).toFun i)
    have hτs : ∀ i, HasType Σ' Γ₀ (s.elimCtx (Δ.snoc (trg k))).2 (τs i) ((s.extend Γ).2.get i) :=
      fun i => by
        have := elimSub_typed s (Δ := Γ.snoc (trg k)) (upSub_typed hτ (trg k)) ((BTree.contRen s).toFun i)
        rwa [(BTree.contRen s).typed i] at this
    have hVs : HasType Σ' Γ₀ (s.elimCtx (Δ.snoc (trg k))).2
        (V.lift.rename (s.elimWk (Δ.snoc (trg k))).toFun) .unit :=
      hV.lift.rename (s.elimWk (Δ.snoc (trg k)))
    have hVps : Pure TEff.pure (V.lift.rename (s.elimWk (Δ.snoc (trg k))).toFun) :=
      hVp.lift.rename _
    have ih := absK_known b (e.rename (s.weaken Γ)) (next s) τs hτs hVs hVps
    have hsub : (fun j => elimSub s (Δ := (Γ.snoc Bit).snoc (trg k)) (Δ' := Δ.snoc (trg k))
        (Tm.upSub (Fin.cases (injB b V) τ)) ((absRen s).toFun j)) =
        Fin.cases (injB b (V.lift.rename (s.elimWk (Δ.snoc (trg k))).toFun)) τs := by
      funext j
      cases j using Fin.cases with
      | zero =>
        change elimSub s _ ((s.elimWk _).toFun 1) = _
        rw [elimSub_wk]
        cases b <;> rfl
      | succ x =>
        exact elimSub_elimRen s (Δ' := Δ.snoc (trg k))
          ((BoundCtx.Renaming.succ Γ Bit).comp (BoundCtx.Renaming.succ (Γ.snoc Bit) (trg k)))
          (BoundCtx.Renaming.succ Γ (trg k)) 0 rfl 0 rfl
          (Tm.upSub (Fin.cases (injB b V) τ)) (Tm.upSub τ) (fun j => rfl) rfl x
    rw [hsub]
    exact ih

end Abs

section Syntax2

variable {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α}

theorem bsubst_skip {m : Nat} (X : Tm Empty Σ' m) :
    X.bsubst (fun i => .bv i.succ.succ) = (X.lift).underBinder := by
  rw [Tm.underBinder, Tm.lift, Tm.rename_comp, ← Tm.bsubst_bv_eq_rename]
  rfl

/-- **Pruning a repeated key**: below `test(e)`, every test keyed by the same
`e` resolves to the branch, derivably. -/
theorem test_pruneK (e : Free Σ' false Γ (.base a₀)) (L R : KT Γ A) :
    Equiv TEff.pure Γ₀ Γ (KTree.test e L R).term
      (KTree.test e (L.prune e true) (R.prune e false)).term A := by
  have hs := keyTest_typed e
  have hps := keyTest_pure e
  have hT0 := absK_typed e (KTree.test e L R)
  have shape : absK e (KTree.test e L R) = .case (.bv 0) (absK e L).lift (absK e R).lift := by
    simp [absK]
  have beta := Equiv.letBeta hps hs hT0
  rw [absK_inst] at beta
  rw [shape] at beta
  have hM : HasType Σ' Γ₀ ((Γ.snoc Bit).snoc .unit) (absK e L).lift A := (absK_typed e L).lift
  have hN : HasType Σ' Γ₀ ((Γ.snoc Bit).snoc .unit) (absK e R).lift A := (absK_typed e R).lift
  have known := Sum.case_known (pe := TEff.pure) hM hN
  have eL : ((absK e L).lift).bsubst knownInl =
      (absK e L).bsubst (Fin.cases (injB true (.bv 0)) (fun i => .bv i.succ.succ)) := by
    rw [Tm.lift, Tm.bsubst_rename]
    apply Tm.bsubst_congr
    intro j
    cases j using Fin.cases <;> rfl
  have eR : ((absK e R).lift).bsubst knownInr =
      (absK e R).bsubst (Fin.cases (injB false (.bv 0)) (fun i => .bv i.succ.succ)) := by
    rw [Tm.lift, Tm.bsubst_rename]
    apply Tm.bsubst_congr
    intro j
    cases j using Fin.cases <;> rfl
  rw [eL, eR] at known
  have hτ : ∀ i, HasType Σ' Γ₀ ((Γ.snoc Bit).snoc .unit)
      ((fun i => .bv i.succ.succ : Fin n → Tm Empty Σ' (n + 2)) i) (Γ.get i) := fun i => .bv
  have kL := absK_known true e L _ hτ (V := .bv 0) .bv .bv
  have kR := absK_known false e R _ hτ (V := .bv 0) .bv .bv
  rw [bsubst_skip] at kL kR
  have hl := (L.prune e true).termDer.toHasType.lift (B := .unit)
  have hr := (R.prune e false).termDer.toHasType.lift (B := .unit)
  have bc := Equiv.bindCase (pureEff := TEff.pure) hs hl hr
  exact beta.symm.trans ((Equiv.let₁ (.refl hs) (known.trans
    (Equiv.case (.refl .bv) kL kR))).trans bc.symm)

/-- **Splitting on a key**: insert `test(e)` and prune both branches. -/
theorem split_equivK (e : Free Σ' false Γ (.base a₀)) (T : KT Γ A) :
    Equiv TEff.pure Γ₀ Γ T.term (KTree.test e (T.prune e true) (T.prune e false)).term A :=
  (key_insert e T.termDer.toHasType).trans (test_pruneK e T T)

end Syntax2

/-! ## Bookkeeping -/

section Book

theorem prune_avoid (b : Bool) : ∀ {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α}
    (e : Free Σ' false Γ (.base a₀)) (T : KT Γ A), (T.prune e b).Avoid e
  | _, _, _, _, .leaf _ => trivial
  | _, _, _, e, .test e' L R => by
    by_cases h : e' = e
    · subst h
      cases b
      · simpa [KTree.prune] using prune_avoid false e' R
      · simpa [KTree.prune] using prune_avoid true e' L
    · simp only [KTree.prune, h, ite_false]
      exact ⟨h, prune_avoid b e L, prune_avoid b e R⟩
  | _, Γ, _, e, .req k p v next => fun s => prune_avoid b (e.rename (s.weaken Γ)) (next s)

theorem prune_tleaves (b : Bool) : ∀ {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α}
    (e : Free Σ' false Γ (.base a₀)) (T : KT Γ A), T.TLeaves → (T.prune e b).TLeaves
  | _, _, _, _, .leaf _, h => h
  | _, _, _, e, .test e' L R, h => by
    by_cases he : e' = e
    · subst he
      cases b
      · simpa [KTree.prune] using prune_tleaves false e' R h.2
      · simpa [KTree.prune] using prune_tleaves true e' L h.1
    · simp only [KTree.prune, he, ite_false]
      exact ⟨prune_tleaves b e L h.1, prune_tleaves b e R h.2⟩
  | _, Γ, _, e, .req k p v next, h => fun s => prune_tleaves b (e.rename (s.weaken Γ)) (next s) (h s)

section Flat

variable {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α}

theorem size_posK : ∀ T : KT Γ A, 1 ≤ T.size
  | .leaf _ => le_rfl
  | .test _ L R => by simp only [KTree.size]; omega
  | .req _ _ _ _ => by simp only [KTree.size]; omega

end Flat

end Book

variable [∀ k, Preorder (P k)]

theorem trun_free (δ : Code Σ' → Bool) {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α}
    (v : Free Σ' false Γ A) (ρ : BoundEnv (CVal α Σ') Γ) :
    trun δ v.derivation ρ = pure (v.eval ρ) := by
  rw [trun_eq_ocrun δ _ (free_tfree v), PreProdProofs.ocrun_free]

/-! ## Semantics -/

section Semantics

variable {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α}

/-- **A keyed test answers from the code of its key.** -/
theorem trun_testK (δ : Code Σ' → Bool) (e : Free Σ' false Γ (.base a₀)) (L R : KT Γ A)
    (ρ : BoundEnv (CVal α Σ') Γ) :
    trun δ (KTree.test e L R).termDer ρ =
      if δ (e.eval ρ) then trun δ L.termDer ρ else trun δ R.termDer ρ := by
  have hc := trun_free δ e ρ
  change trun δ (.case (.op (f := (TSig.test : Σ')) e.derivation)
    (L.termDer.lift (B := .unit)) (R.termDer.lift (B := .unit))) ρ = _
  rw [← trun_lift δ L.termDer ρ (show CVal α Σ' Ty.unit from PUnit.unit),
    ← trun_lift δ R.termDer ρ (show CVal α Σ' Ty.unit from PUnit.unit)]
  unfold trun at hc ⊢
  simp only [LocallyNameless.Derivation.denote]
  rw [hc, pure_bind]
  change (testModel δ).eval TSig.test (e.eval ρ) >>= _ = _
  rw [tag_eval_test]
  cases δ (e.eval ρ)
  · simp only [pure_bind]; rfl
  · simp only [pure_bind]; rfl

/-- Running an instantiation at a pure value is running the body at the value. -/
theorem trun_instantiate (δ : Code Σ' → Bool) {X : Ty α} {K : Tm Empty Σ' (n + 1)}
    {V : Tm Empty Σ' n} (dV : Derivation Σ' Γ₀ Γ V X) (hVp : Pure TEff.pure V)
    (dK : Derivation Σ' Γ₀ (Γ.snoc X) K A) (dI : Derivation Σ' Γ₀ Γ (K.instantiate V) A)
    (ρ : BoundEnv (CVal α Σ') Γ) (v : CVal α Σ' X) (hv : trun δ dV ρ = pure v) :
    trun δ dI ρ = trun δ dK (ρ.snoc v) := by
  have e := Equiv.letBeta (pureEff := TEff.pure) hVp dV.toHasType dK.toHasType
  rw [← trun_of_abortEquiv δ (.let₁ dV dK) dI (.equiv e) ρ]
  change (trun δ dV ρ >>= fun x => trun δ dK (ρ.snoc x)) = _
  rw [hv, pure_bind]

/-- **Repeated keys share their answer**: wherever the model answers `b` at
the key's code, pruning the key to `b` does not change the runs, at every
valuation, through requests (the key's code is kept by every reply shape's
weakening). Derived from the derivable pruning (`absK_inst`, `absK_known`) and
let beta, so no reply decomposition is needed. -/
theorem trun_prune (δ : Code Σ' → Bool) (e : Free Σ' false Γ (.base a₀)) (b : Bool)
    (ρ : BoundEnv (CVal α Σ') Γ) (hb : δ (e.eval ρ) = b) (T : KT Γ A) :
    trun δ (T.prune e b).termDer ρ = trun δ T.termDer ρ := by
  obtain ⟨dK⟩ := Derivation.ofHasType (absK_typed e T)
  let dP : Derivation Σ' Γ₀ Γ (.op (TSig.test : Σ') e.term) Bit := .op (f := (TSig.test : Σ')) e.derivation
  have hvP : trun δ dP ρ =
      pure (if δ (e.eval ρ) then (Sum.inl PUnit.unit : CVal α Σ' Bit) else Sum.inr PUnit.unit) := by
    change (trun δ e.derivation ρ >>= fun x => (testModel δ).eval TSig.test x) = _
    rw [trun_free, pure_bind]
    exact tag_eval_test δ _
  obtain ⟨dI⟩ := Derivation.ofHasType ((absK_typed e T).instantiate dP.toHasType)
  have hT : trun δ T.termDer ρ = trun δ dI ρ :=
    trun_of_abortEquiv δ T.termDer dI (by rw [absK_inst]; exact Refinement.refl T.termDer.toHasType) ρ
  rw [hT, trun_instantiate δ dP (keyTest_pure e) dK dI ρ _ hvP, hb]
  have known := absK_known b e T Tm.bv (fun i => .bv) (V := .unit) .unit .unit
  rw [Tm.bsubst_id] at known
  cases b with
  | true =>
    let dV : Derivation Σ' Γ₀ Γ (Tm.inl (Tm.unit : Tm Empty Σ' n)) Bit := .inl .unit
    obtain ⟨dJ⟩ := Derivation.ofHasType ((absK_typed e T).instantiate dV.toHasType)
    rw [trun_of_abortEquiv δ _ dJ (.equiv known.symm) ρ,
      trun_instantiate δ dV (.inl .unit) dK dJ ρ (Sum.inl PUnit.unit) (by
        change (trun δ (.unit : Derivation Σ' Γ₀ Γ _ _) ρ >>= fun x => pure (Sum.inl x)) = _
        exact pure_bind _ _)]
    rfl
  | false =>
    let dV : Derivation Σ' Γ₀ Γ (Tm.inr (Tm.unit : Tm Empty Σ' n)) Bit := .inr .unit
    obtain ⟨dJ⟩ := Derivation.ofHasType ((absK_typed e T).instantiate dV.toHasType)
    rw [trun_of_abortEquiv δ _ dJ (.equiv known.symm) ρ,
      trun_instantiate δ dV (.inr .unit) dK dJ ρ (Sum.inr PUnit.unit) (by
        change (trun δ (.unit : Derivation Σ' Γ₀ Γ _ _) ρ >>= fun x => pure (Sum.inr x)) = _
        exact pure_bind _ _)]
    rfl

end Semantics

/-! ## Key codes under reply shapes -/

section Codes

omit [∀ k, Preorder (P k)] in
/-- **Renaming a key reads its code through the renaming.** -/
theorem free_eval_rename {n m : Nat} {Γ : BoundCtx (Ty α) n} {Γ' : BoundCtx (Ty α) m}
    (w : BoundCtx.Renaming Γ Γ') {A : Ty α} (e : Free Σ' false Γ A) (ρ : BoundEnv (CVal α Σ') Γ') :
    (e.rename w).eval ρ = e.eval (PreProdProofs.cpullEnv w ρ) := by
  induction e with
  | var i a h => simp only [Free.rename, Free.eval, PreProdProofs.cpullEnv, cast_cast]
  | unit => rfl
  | pair a b iha ihb => exact congrArg₂ Prod.mk iha ihb
  | inl a ih => exact congrArg Sum.inl ih
  | inr b ih => exact congrArg Sum.inr ih
  | app f hf prod a p x ih =>
    change Code.app f (pathTag p (encode ((x.rename w).eval ρ))) = _
    rw [ih]
    rfl

omit [∀ k, Preorder (P k)] in
/-- **A key's code is kept by a reply shape's weakening**, at every
environment of the shape that agrees with the older slots. -/
theorem key_code_weaken {n : Nat} {Γ : BoundCtx (Ty α) n} {R : Ty α} (s : Shape R)
    (e : Free Σ' false Γ (.base a₀)) (ρ : BoundEnv (CVal α Σ') Γ)
    (ρ' : BoundEnv (CVal α Σ') (s.extend Γ).2)
    (agree : ∀ i, HEq (ρ' ((s.weaken Γ).toFun i)) (ρ i)) :
    (e.rename (s.weaken Γ)).eval ρ' = e.eval ρ := by
  rw [free_eval_rename]
  congr 1
  funext i
  exact eq_of_heq ((cast_heq _ _).trans (agree i))

omit [∀ k, Preorder (P k)] in
/-- **Fresh reply atoms cannot collide with earlier keys**: at the canonical
fresh extension of the canonical input codes, a key over the reply's extended
context that is not the renaming of an earlier key has a different code. -/
theorem fresh_key_ne {n : Nat} {Γ : BoundCtx (Ty α) n} (hΓ : Atomic Γ) {R : Ty α} (s : Shape R)
    (e : Free Σ' false Γ (.base a₀)) (e' : Free Σ' false (s.extend Γ).2 (.base a₀))
    (h : e' ≠ e.rename (s.weaken Γ)) :
    e'.eval (MixedProofs.Shape.cfreshEnv s (codeEnv hΓ) n) ≠ e.eval (codeEnv hΓ) := fun hc => by
  obtain ⟨sep, bnd⟩ := MixedProofs.Shape.cfreshEnv_separated s
    (MixedProofs.codeEnv_separated (Φ := Σ') hΓ) (MixedProofs.codeEnv_bounded (Φ := Σ') hΓ)
  rw [← key_code_weaken s e _ _ (MixedProofs.Shape.cfreshEnv_agree s _ n)] at hc
  exact h (MixedProofs.eval_injective_of sep bnd hc)

omit [∀ k, Preorder (P k)] in
/-- **Generator codes are not atom codes**: a generator result's code is an
application code, never an input code. -/
theorem gen_code_ne_input {n : Nat} {Γ : BoundCtx (Ty α) n} (f : Σ')
    (hf : IsPure false f) (prod : ProdTy (instrTrg (τ := Ty α) f)) (p : LeafPath (instrTrg (τ := Ty α) f) a₀)
    (x : Free Σ' false Γ (instrSrc (τ := Ty α) f)) (ρ : BoundEnv (CVal α Σ') Γ) (k : Nat) :
    (Free.app f hf prod a₀ p x).eval ρ ≠ (Code.input k : Code Σ') := fun h => by
  cases h

end Codes

/-! ## Runs of requests -/

/-- At the canonical reply of a shape over fresh codes, a request body runs
that shape's continuation tree at the shape's fresh environment. -/
theorem trun_body_shapeK (δ : Code Σ' → Bool) {n : Nat} {Γ : BoundCtx (Ty α) n} {A R : Ty α}
    (next : (s : Shape R) → KT (s.extend Γ).2 A) (ρ : BoundEnv (CVal α Σ') Γ) (N : Nat)
    (s : Shape R) :
    trun δ (elimDer R (Γ.snoc R) 0 rfl (fun s => (next s).termDer.rename (BTree.contRen s)))
      (ρ.snoc (shapeReply s ρ N)) =
      trun δ (next s).termDer (MixedProofs.Shape.cfreshEnv s ρ N) := by
  obtain ⟨ρJ, h1, _, h3⟩ := trun_elimDer δ s (BoundCtx.Renaming.succ Γ R) 0 rfl
    (fun s => (next s).termDer.rename (BTree.contRen s)) (ρ.snoc (shapeReply s ρ N))
    (MixedProofs.Shape.cfreshEnv s ρ N) (fun j => (MixedProofs.Shape.cfreshEnv_agree s ρ N j).symm)
    HEq.rfl
  rw [h3]
  exact trun_rename δ _ _ _ _ h1

/-- **Cancelling a keyed tree's request** with the same key and operand: the
continuations of a shape have included runs at its canonical fresh reply. -/
theorem cancel_reqK (δ : Code Σ' → Bool) {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} (k : K)
    (p q : P k) (v : Free Σ' false Γ (src k)) (next next' : (s : Shape (trg k)) → KT (s.extend Γ).2 A)
    (ρ : BoundEnv (CVal α Σ') Γ) (N : Nat)
    (h : Tagged.outcomes (trun δ (KTree.req k p v next).termDer ρ) ⊆
      Tagged.outcomes (trun δ (KTree.req k q v next').termDer ρ)) (s : Shape (trg k)) :
    Tagged.outcomes (trun δ (next s).termDer (MixedProofs.Shape.cfreshEnv s ρ N)) ⊆
      Tagged.outcomes (trun δ (next' s).termDer (MixedProofs.Shape.cfreshEnv s ρ N)) := by
  have hc := request_cancel_reply δ k p q v _ _ ρ h (shapeReply s ρ N)
  rw [trun_body_shapeK, trun_body_shapeK] at hc
  exact hc

local notation "Qd" => Ordered.caseTheory (tTheory (G := G) (gsrc := gsrc) (gtrg := gtrg)
  (K := K) (P := P) (src := src) (trg := trg) (a₀ := a₀))

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestProofs
