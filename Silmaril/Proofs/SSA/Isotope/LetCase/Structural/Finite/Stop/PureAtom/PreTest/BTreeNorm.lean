module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.BTree.Norm.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.BTreeCtx

/-! # Proofs: the fragment normalizer

- `normK_equiv`: for every recognized computation `t`, assignment `σ`, and
  continuation term `K` whose openings at every renaming and returned value are
  derivably the continuation trees, `let x = t[σ] in K` is derivably equal
  (`AbortEquiv` at `TEff.pure`) to `normK`. Each step is a derivable equation:
  let beta at a value; at a request or a test, let congruence with shape
  extensionality against the built body (`seq_built`; a test is a request with
  reply `unit + unit`, eliminated by `bindCase`); at `let`, `let₂` and `case`,
  let associativity and the commuting conversions (`bindLet`, `bindLetPair`,
  `bindPair`, `bindLetCase`, `bindCase`), and the openings of the resulting
  continuation at the returned value (`pair_open`, `inl_open`, `inr_open`:
  pair, case and let beta under the substitution). No run or denotation is
  used;
- `norm_equiv`: the same for `BTree.norm`, by `normK_equiv` at bound terms and
  scrutinees;
- `norm_tleaves`: on the syntactic fragment `Frag`, every leaf is test-free.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestProofs

open LocallyNameless (AbortEquiv Derivation Equiv HasType Pure Refinement Tm)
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
local notation "BT" => BTree G gsrc gtrg K P src trg a₀

/-! ## Substitution bookkeeping -/

section Subst

variable {n m : Nat} {Γ : BoundCtx (Ty α) n} {Δ : BoundCtx (Ty α) m}

theorem evalValue_term (σ : Assignment Γ Δ) {v : Tm Empty Σ' n} {C : Ty α}
    (d : Derivation Σ' Γ₀ Γ v C) (h : isValue v = true) :
    ((evalValue σ d h).term : Tm Empty Σ' m) = v.bsubst (Assignment.terms σ) := by
  induction d with
  | bv => rfl
  | unit => rfl
  | pair da db iha ihb => exact congrArg₂ Tm.pair (iha σ _) (ihb σ _)
  | inl da ih => exact congrArg Tm.inl (ih σ _)
  | inr db ih => exact congrArg Tm.inr (ih σ _)
  | fv => cases h
  | op => cases h
  | let₁ => cases h
  | let₂ => cases h
  | case => cases h
  | abort => cases h

theorem snoc_terms (σ : Assignment Γ Δ) {A : Ty α} (v : Symbol Δ A) :
    Assignment.terms (Φ := Σ') (Assignment.snoc σ v) = Fin.cases v.term (Assignment.terms σ) := by
  funext i
  cases i using Fin.cases <;> rfl

theorem terms_typed (σ : Assignment Γ Δ) :
    ∀ j, HasType Σ' Γ₀ Δ (Assignment.terms σ j) (Γ.get j) := fun j => symbol_typed (σ j)

/-- Opening a substituted continuation at a shape is substituting the shape's
assignment. -/
theorem open_bsubst (σ : Assignment Γ Δ) {R : Ty α} (s : Shape R) (b : Tm Empty Σ' (n + 1)) :
    s.open Δ (b.bsubst (Tm.upSub (Assignment.terms σ))) =
      b.bsubst (Assignment.terms (openAssign σ s)) := by
  rw [Shape.open, Tm.bsubst_comp]
  apply Tm.bsubst_congr
  intro j
  cases j using Fin.cases with
  | zero => rfl
  | succ i =>
    change (Tm.lift ((σ i).term)).bsubst _ = ((σ i).rename (s.weaken Δ)).term
    rw [Symbol.rename_term, Tm.lift, Tm.bsubst_rename, ← Tm.bsubst_bv_eq_rename]
    rfl

theorem tfree_bsubst : ∀ {n m : Nat} (t : Tm Empty Σ' n) (θ : Fin n → Tm Empty Σ' m),
    TFree t → (∀ i, TFree (θ i)) → TFree (t.bsubst θ)
  | _, _, .fv x, _, _, _ => x.elim
  | _, _, .bv i, _, _, hθ => hθ i
  | _, _, .unit, _, _, _ => trivial
  | _, _, .op _ a, θ, h, hθ => ⟨h.1, tfree_bsubst a θ h.2 hθ⟩
  | _, _, .let₁ a b, θ, h, hθ => ⟨tfree_bsubst a θ h.1 hθ, tfree_bsubst b _ h.2 (upSub_tfree hθ)⟩
  | _, _, .pair a b, θ, h, hθ => ⟨tfree_bsubst a θ h.1 hθ, tfree_bsubst b θ h.2 hθ⟩
  | _, _, .let₂ a b, θ, h, hθ =>
    ⟨tfree_bsubst a θ h.1 hθ, tfree_bsubst b _ h.2 (upSub_tfree (upSub_tfree hθ))⟩
  | _, _, .inl a, θ, h, hθ => tfree_bsubst a θ h hθ
  | _, _, .inr a, θ, h, hθ => tfree_bsubst a θ h hθ
  | _, _, .case e l r, θ, h, hθ => ⟨tfree_bsubst e θ h.1 hθ, tfree_bsubst l _ h.2.1 (upSub_tfree hθ),
      tfree_bsubst r _ h.2.2 (upSub_tfree hθ)⟩
  | _, _, .abort a, θ, h, hθ => tfree_bsubst a θ h hθ
where
  upSub_tfree {n m : Nat} {θ : Fin n → Tm Empty Σ' m} (hθ : ∀ i, TFree (θ i)) :
      ∀ i, TFree (Tm.upSub θ i) := fun i => by
    cases i using Fin.cases with
    | zero => trivial
    | succ i => exact tfree_rename _ _ (hθ i)

theorem symbol_tfree {A : Ty α} (v : Symbol Δ A) : TFree (v.term : Tm Empty Σ' m) := by
  induction v with
  | var => trivial
  | unit => trivial
  | pair _ _ iha ihb => exact ⟨iha, ihb⟩
  | inl _ ih => exact ih
  | inr _ ih => exact ih

theorem normLeaf_tl {t : Tm Empty Σ' n} {A : Ty α} (d : Derivation Σ' Γ₀ Γ t A)
    (σ : Assignment Γ Δ) (h : TFree t) : (normLeaf d σ).TLeaves :=
  tfree_bsubst t _ h (fun i => symbol_tfree (σ i))

end Subst

/-! ## Opening continuations -/

section Cont

variable {m k : Nat} {Δ : BoundCtx (Ty α) m} {Δ' : BoundCtx (Ty α) k}

/-- A continuation's newest slot at a value, its older slots renamed. -/
abbrev contSub {X : Ty α} (ρ : BoundCtx.Renaming Δ Δ') (v : Symbol Δ' X) :
    Fin (m + 1) → Tm Empty Σ' k :=
  Fin.cases v.term (fun i => .bv (ρ.toFun i))

/-- The two newest slots at two values, the older slots renamed. -/
abbrev contSub₂ {A B : Ty α} (ρ : BoundCtx.Renaming Δ Δ') (x : Symbol Δ' A)
    (y : Symbol Δ' B) : Fin (m + 2) → Tm Empty Σ' k :=
  Fin.cases y.term (Fin.cases x.term (fun i => .bv (ρ.toFun i)))

theorem contSub_typed {X : Ty α} (ρ : BoundCtx.Renaming Δ Δ') (v : Symbol Δ' X) :
    ∀ j, HasType Σ' Γ₀ Δ' (contSub ρ v j) ((Δ.snoc X).get j) := fun j => by
  cases j using Fin.cases with
  | zero => exact symbol_typed v
  | succ i => exact (ρ.typed i) ▸ .bv

theorem upSub_contSub {n : Nat} {Γ : BoundCtx (Ty α) n} {X : Ty α} (σ : Assignment Γ Δ)
    (ρ : BoundCtx.Renaming Δ Δ') (v : Symbol Δ' X) (b : Tm Empty Σ' (n + 1)) :
    (b.bsubst (Tm.upSub (Assignment.terms σ))).bsubst (contSub ρ v) =
      b.bsubst (Assignment.terms (Assignment.snoc (renameAssign σ ρ) v)) := by
  rw [Tm.bsubst_comp]
  apply Tm.bsubst_congr
  intro j
  cases j using Fin.cases with
  | zero => rfl
  | succ i =>
    change (Tm.lift ((σ i).term)).bsubst _ = ((σ i).rename ρ).term
    rw [Symbol.rename_term, Tm.lift, Tm.bsubst_rename, ← Tm.bsubst_bv_eq_rename]
    rfl

theorem upSub₂_contSub₂ {n : Nat} {Γ : BoundCtx (Ty α) n} {A B : Ty α} (σ : Assignment Γ Δ)
    (ρ : BoundCtx.Renaming Δ Δ') (x : Symbol Δ' A) (y : Symbol Δ' B) (c : Tm Empty Σ' (n + 2)) :
    (c.bsubst (Tm.upSub (Tm.upSub (Assignment.terms σ)))).bsubst (contSub₂ ρ x y) =
      c.bsubst (Assignment.terms
        (Assignment.snoc (Assignment.snoc (renameAssign σ ρ) x) y)) := by
  rw [Tm.bsubst_comp]
  apply Tm.bsubst_congr
  intro j
  cases j using Fin.cases with
  | zero => rfl
  | succ j =>
    cases j using Fin.cases with
    | zero => rfl
    | succ i =>
      change (Tm.lift (Tm.lift ((σ i).term))).bsubst _ = ((σ i).rename ρ).term
      rw [Symbol.rename_term, Tm.lift, Tm.lift, Tm.bsubst_rename, Tm.bsubst_rename,
        ← Tm.bsubst_bv_eq_rename]
      rfl

theorem underBinder_contSub {X Y : Ty α} (ρ : BoundCtx.Renaming Δ Δ') (v : Symbol Δ' X)
    (L : Tm Empty Σ' (m + 1)) :
    (L.underBinder).bsubst (Tm.upSub (contSub ρ v)) = L.rename (ρ.up Y).toFun := by
  rw [Tm.underBinder, Tm.bsubst_rename, ← Tm.bsubst_bv_eq_rename]
  apply Tm.bsubst_congr
  intro j
  cases j using Fin.cases <;> rfl

theorem underTwo_contSub {X A B : Ty α} (ρ : BoundCtx.Renaming Δ Δ') (v : Symbol Δ' X)
    (M : Tm Empty Σ' (m + 2)) :
    (M.underTwoBinders).bsubst (Tm.upSub (Tm.upSub (contSub ρ v))) =
      M.rename ((ρ.up A).up B).toFun := by
  rw [Tm.underTwoBinders, Tm.bsubst_rename, ← Tm.bsubst_bv_eq_rename]
  apply Tm.bsubst_congr
  intro j
  cases j using Fin.cases with
  | zero => rfl
  | succ j => cases j using Fin.cases <;> rfl

theorem underUnder_contSub₂ {A B X : Ty α} (ρ : BoundCtx.Renaming Δ Δ') (x : Symbol Δ' A)
    (y : Symbol Δ' B) (K : Tm Empty Σ' (m + 1)) :
    (K.underBinder.underBinder).bsubst (Tm.upSub (contSub₂ ρ x y)) =
      K.rename (ρ.up X).toFun := by
  rw [Tm.underBinder, Tm.underBinder, Tm.rename_comp, Tm.bsubst_rename,
    ← Tm.bsubst_bv_eq_rename]
  apply Tm.bsubst_congr
  intro j
  cases j using Fin.cases <;> rfl

theorem rename_up_inst {A : Ty α} (ρ : BoundCtx.Renaming Δ Δ') (x : Symbol Δ' A)
    (L : Tm Empty Σ' (m + 1)) :
    (L.rename (ρ.up A).toFun).instantiate x.term = L.bsubst (contSub ρ x) := by
  rw [Tm.instantiate, Tm.bsubst_rename]
  apply Tm.bsubst_congr
  intro j
  cases j using Fin.cases <;> rfl

theorem rename_up₂_inst {A B : Ty α} (ρ : BoundCtx.Renaming Δ Δ') (x : Symbol Δ' A)
    (y : Symbol Δ' B) (M : Tm Empty Σ' (m + 2)) :
    (M.rename ((ρ.up A).up B).toFun).bsubst (Fin.cases y.term (Fin.cases x.term Tm.bv)) =
      M.bsubst (contSub₂ ρ x y) := by
  rw [Tm.bsubst_rename]
  apply Tm.bsubst_congr
  intro j
  cases j using Fin.cases with
  | zero => rfl
  | succ j => cases j using Fin.cases <;> rfl

theorem rename_comp_cont {X : Ty α} {k' : Nat} {Δ'' : BoundCtx (Ty α) k'}
    (ρ : BoundCtx.Renaming Δ Δ') (ρ' : BoundCtx.Renaming Δ' Δ'') (w : Symbol Δ'' X)
    (K : Tm Empty Σ' (m + 1)) :
    (K.rename (ρ.up X).toFun).bsubst (contSub ρ' w) = K.bsubst (contSub (ρ.comp ρ') w) := by
  rw [Tm.bsubst_rename]
  apply Tm.bsubst_congr
  intro j
  cases j using Fin.cases <;> rfl

/-- **Opening a `let₂` continuation at a pair value.** -/
theorem pair_open {A B C : Ty α} (ρ : BoundCtx.Renaming Δ Δ') (x : Symbol Δ' A)
    (y : Symbol Δ' B) {M : Tm Empty Σ' (m + 2)} (hM : HasType Σ' Γ₀ ((Δ.snoc A).snoc B) M C) :
    AbortEquiv TEff.pure Γ₀ Δ'
      ((Tm.let₂ (.bv 0) M.underTwoBinders).bsubst (contSub (X := .product A B) ρ (.pair x y)))
      (M.bsubst (contSub₂ ρ x y)) C := by
  change AbortEquiv TEff.pure Γ₀ _ (Tm.let₂ (Tm.pair x.term y.term)
    ((M.underTwoBinders).bsubst (Tm.upSub (Tm.upSub (contSub ρ (.pair x y)))))) _ C
  rw [underTwo_contSub (A := A) (B := B)]
  have hx := symbol_typed (Φ := Σ') x
  have hy := symbol_typed (Φ := Σ') y
  have hMρ := hM.rename ((ρ.up A).up B)
  have e1 := Equiv.pairBeta (pureEff := TEff.pure) hx hy hMρ
  have e2 := Equiv.letBeta (pureEff := TEff.pure) (symbol_pureT x) hx (.let₁ hy.lift hMρ)
  have hlift : (Tm.lift (y.term : Tm Empty Σ' k)).bsubst (Fin.cases x.term Tm.bv) = y.term := by
    rw [Tm.lift, Tm.bsubst_rename]
    exact Tm.bsubst_id _
  change Equiv _ _ _ _ (Tm.let₁ ((Tm.lift (y.term : Tm Empty Σ' k)).bsubst
    (Fin.cases x.term Tm.bv)) ((M.rename ((ρ.up A).up B).toFun).bsubst
      (Tm.upSub (Fin.cases x.term Tm.bv)))) _ at e2
  rw [hlift] at e2
  have hcases : ∀ j, HasType Σ' Γ₀ Δ' (Fin.cases (x.term : Tm Empty Σ' k) Tm.bv j)
      ((Δ'.snoc A).get j) := fun j => by
    cases j using Fin.cases with
    | zero => exact hx
    | succ j => exact .bv
  have e3 := Equiv.letBeta (pureEff := TEff.pure) (symbol_pureT y) hy
    (hMρ.bsubst (upSub_typed hcases B))
  rw [inst_upSub, rename_up₂_inst] at e3
  exact .equiv (e1.trans (e2.trans e3))

/-- **Opening a `case` continuation at a left injection.** -/
theorem inl_open {A B C : Ty α} (ρ : BoundCtx.Renaming Δ Δ') (x : Symbol Δ' A)
    {L R : Tm Empty Σ' (m + 1)} (hL : HasType Σ' Γ₀ (Δ.snoc A) L C)
    (hR : HasType Σ' Γ₀ (Δ.snoc B) R C) :
    AbortEquiv TEff.pure Γ₀ Δ'
      ((Tm.case (.bv 0) L.underBinder R.underBinder).bsubst
        (contSub (X := .coprod A B) ρ (.inl x)))
      (L.bsubst (contSub ρ x)) C := by
  change AbortEquiv TEff.pure Γ₀ _ (Tm.case (Tm.inl x.term)
    ((L.underBinder).bsubst (Tm.upSub (contSub ρ (.inl x))))
    ((R.underBinder).bsubst (Tm.upSub (contSub ρ (.inl x))))) _ C
  rw [underBinder_contSub (Y := A), underBinder_contSub (Y := B)]
  have hx := symbol_typed (Φ := Σ') x
  have e1 := Equiv.caseBetaL (pureEff := TEff.pure) hx (hL.rename (ρ.up A)) (hR.rename (ρ.up B))
  have e2 := Equiv.letBeta (pureEff := TEff.pure) (symbol_pureT x) hx (hL.rename (ρ.up A))
  rw [rename_up_inst] at e2
  exact .equiv (e1.trans e2)

/-- **Opening a `case` continuation at a right injection.** -/
theorem inr_open {A B C : Ty α} (ρ : BoundCtx.Renaming Δ Δ') (y : Symbol Δ' B)
    {L R : Tm Empty Σ' (m + 1)} (hL : HasType Σ' Γ₀ (Δ.snoc A) L C)
    (hR : HasType Σ' Γ₀ (Δ.snoc B) R C) :
    AbortEquiv TEff.pure Γ₀ Δ'
      ((Tm.case (.bv 0) L.underBinder R.underBinder).bsubst
        (contSub (X := .coprod A B) ρ (.inr y)))
      (R.bsubst (contSub ρ y)) C := by
  change AbortEquiv TEff.pure Γ₀ _ (Tm.case (Tm.inr y.term)
    ((L.underBinder).bsubst (Tm.upSub (contSub ρ (.inr y))))
    ((R.underBinder).bsubst (Tm.upSub (contSub ρ (.inr y))))) _ C
  rw [underBinder_contSub (Y := A), underBinder_contSub (Y := B)]
  have hy := symbol_typed (Φ := Σ') y
  have e1 := Equiv.caseBetaR (pureEff := TEff.pure) hy (hL.rename (ρ.up A)) (hR.rename (ρ.up B))
  have e2 := Equiv.letBeta (pureEff := TEff.pure) (symbol_pureT y) hy (hR.rename (ρ.up B))
  rw [rename_up_inst] at e2
  exact .equiv (e1.trans e2)

end Cont

/-- **Sequencing with a built body**: a computation followed by a continuation
whose openings at every shape are the trees `C s` is derivably the
computation followed by the body built from `C`. -/
theorem seq_built {m : Nat} {Δ : BoundCtx (Ty α) m} {X A : Ty α} {e : Tm Empty Σ' m}
    (he : HasType Σ' Γ₀ Δ e X) {K : Tm Empty Σ' (m + 1)} (hK : HasType Σ' Γ₀ (Δ.snoc X) K A)
    (C : (s : Shape X) → BT (s.extend Δ).2 A)
    (hC : ∀ s, AbortEquiv TEff.pure Γ₀ (s.extend Δ).2 (s.open Δ K) (C s).term A) :
    AbortEquiv TEff.pure Γ₀ Δ (.let₁ e K)
      (.let₁ e (elimAt X (Δ.snoc X) 0 (fun s => (C s).term.rename (BTree.contRen s).toFun))) A :=
  Refinement.let₁ (Refinement.refl he) (MixedProofs.shape_ext_at X hK
    (elimAt_hasType X (Δ.snoc X) 0 rfl (fun s => (C s).termDer.toHasType.rename (BTree.contRen s)))
    (fun s => (hC s).trans (.equiv (open_built (fun s => (C s).term)
      (fun s => (C s).termDer.toHasType) s).symm)))

/-! ## Derivable correctness of the continuation normalizer -/

/-- **`normK` is derivably the computation followed by its continuation.** -/
theorem normK_equiv {A : Ty α} : ∀ {n : Nat} {Γ : BoundCtx (Ty α) n} {t : Tm Empty Σ' n}
    {X : Ty α} (d : Derivation Σ' Γ₀ Γ t X) (h : isComp t = true) {m : Nat}
    {Δ : BoundCtx (Ty α) m} (σ : Assignment Γ Δ) (K : Tm Empty Σ' (m + 1)),
    HasType Σ' Γ₀ (Δ.snoc X) K A →
    ∀ (k : {m' : Nat} → {Δ' : BoundCtx (Ty α) m'} → BoundCtx.Renaming Δ Δ' → Symbol Δ' X →
      BT Δ' A),
    (∀ {m' : Nat} {Δ' : BoundCtx (Ty α) m'} (ρ : BoundCtx.Renaming Δ Δ') (v : Symbol Δ' X),
      AbortEquiv TEff.pure Γ₀ Δ' (K.bsubst (contSub ρ v)) (k ρ v).term A) →
    AbortEquiv TEff.pure Γ₀ Δ (.let₁ (t.bsubst (Assignment.terms σ)) K) (normK d h σ k).term A := by
  have value : ∀ {m : Nat} {Δ : BoundCtx (Ty α) m} {X : Ty α} (K : Tm Empty Σ' (m + 1)),
      HasType Σ' Γ₀ (Δ.snoc X) K A →
      ∀ (k : {m' : Nat} → {Δ' : BoundCtx (Ty α) m'} → BoundCtx.Renaming Δ Δ' → Symbol Δ' X →
        BT Δ' A),
      (∀ {m' : Nat} {Δ' : BoundCtx (Ty α) m'} (ρ : BoundCtx.Renaming Δ Δ') (v : Symbol Δ' X),
        AbortEquiv TEff.pure Γ₀ Δ' (K.bsubst (contSub ρ v)) (k ρ v).term A) →
      ∀ v : Symbol Δ X, AbortEquiv TEff.pure Γ₀ Δ (.let₁ v.term K) (k (.id Δ) v).term A := by
    intro m Δ X K hK k hk v
    have e := Equiv.letBeta (pureEff := TEff.pure) (symbol_pureT v) (symbol_typed (Φ := Σ') v) hK
    exact (Refinement.equiv e).trans (hk (.id Δ) v)
  intro n Γ t X d
  induction d with
  | fv h => intro hc; cases hc
  | abort _ _ => intro hc; cases hc
  | bv => intro hc m Δ σ K hK k hk; exact value K hK k hk (σ _)
  | unit => intro hc m Δ σ K hK k hk; exact value K hK k hk .unit
  | pair da db _ _ =>
    intro hc m Δ σ K hK k hk
    have := value K hK k hk (evalValue σ (.pair da db) (by simpa [isComp, isValue] using hc))
    rwa [evalValue_term] at this
  | inl da _ =>
    intro hc m Δ σ K hK k hk
    have := value K hK k hk (evalValue σ (.inl (B := _) da) (by simpa [isComp, isValue] using hc))
    rwa [evalValue_term] at this
  | inr db _ =>
    intro hc m Δ σ K hK k hk
    have := value K hK k hk (evalValue σ (.inr (A := _) db) (by simpa [isComp, isValue] using hc))
    rwa [evalValue_term] at this
  | @op n Γ f v dv _ =>
    intro hc m Δ σ K hK k hk
    rcases f with g | ⟨kk | u, p⟩
    · cases hc
    · -- an effectful request on a value
      have hv : isValue v = true := hc
      have hop : (v.bsubst (Assignment.terms σ)) =
          (Free.ofSymbol (Φ := Σ') (pe := false) (evalValue σ dv hv)).term := by
        rw [MixedProofs.ofSymbol_term, evalValue_term]
      change AbortEquiv TEff.pure Γ₀ _ (Tm.let₁ (Tm.op (TSig.eprim kk p) (v.bsubst _)) K)
        (Tm.let₁ (Tm.op (TSig.eprim kk p) (Free.ofSymbol (evalValue σ dv hv)).term)
          (elimAt (trg kk) (Δ.snoc (trg kk)) 0 (fun s =>
            (k (s.weaken Δ) (s.symbol Δ)).term.rename (BTree.contRen s).toFun))) A
      rw [hop]
      have hv' := (Free.ofSymbol (Φ := Σ') (pe := false) (evalValue σ dv hv)).derivation.toHasType
      exact seq_built (HasType.op (Φ := Σ') (Γ := Γ₀) (f := (TSig.eprim kk p : Σ')) hv') hK
        (fun s => k (s.weaken Δ) (s.symbol Δ)) (fun s => hk (s.weaken Δ) (s.symbol Δ))
    · -- the test on a value
      cases u
      change Unit at p
      cases p
      have hv : isValue v = true := hc
      have hve := evalValue_term σ dv hv
      change AbortEquiv _ _ _ _
        (match evalValue σ dv hv with
          | .var j _ hj => BTree.test j hj (k (.id Δ) (.inl .unit)) (k (.id Δ) (.inr .unit))).term A
      generalize evalValue σ dv hv = w at hve ⊢
      cases w with
      | var j a hj =>
        change (Tm.bv j : Tm Empty Σ' m) = _ at hve
        change AbortEquiv TEff.pure Γ₀ _ (Tm.let₁ (Tm.op TSig.test (v.bsubst _)) K)
          (Tm.case (.op TSig.test (.bv j)) (k (.id Δ) (.inl .unit)).term.lift
            (k (.id Δ) (.inr .unit)).term.lift) A
        rw [← hve]
        have hx : HasType Σ' Γ₀ Δ (Tm.bv j) (.base a₀) := hj ▸ .bv
        have he := HasType.op (Φ := Σ') (Γ := Γ₀) (f := (TSig.test : Σ')) hx
        have sb := seq_built he hK (fun s => k (s.weaken Δ) (s.symbol Δ))
          (fun s => hk (s.weaken Δ) (s.symbol Δ))
        have hl := (k (.id Δ) (.inl .unit)).termDer.toHasType.lift (B := .unit)
        have hr := (k (.id Δ) (.inr .unit)).termDer.toHasType.lift (B := .unit)
        have bc := Equiv.bindCase (pureEff := TEff.pure) he hl hr
        refine sb.trans (AbortEquiv.symm (Refinement.equiv ?_))
        have hu : ∀ (T : BT Δ A), (T.term.lift).underBinder = T.term.rename
            (fun i => i.succ.succ : Fin m → Fin (m + 2)) := fun T => by
          rw [Tm.underBinder, Tm.lift, Tm.rename_comp]
          rfl
        rw [hu, hu] at bc
        exact bc
  | @let₁ n Γ a b A₁ B₁ da db iha ihb =>
    intro hc m Δ σ K hK k hk
    have hθ : ∀ j, HasType Σ' Γ₀ Δ (Assignment.terms σ j) (Γ.get j) := terms_typed σ
    have ha' := da.toHasType.bsubst hθ
    have hb' := db.toHasType.bsubst (upSub_typed hθ A₁)
    have e1 := Equiv.bindLet (pureEff := TEff.pure) ha' hb' hK
    refine (Refinement.equiv e1).trans (iha _ σ _ (.let₁ hb' hK.underBinder) _ (fun ρ v => ?_))
    change AbortEquiv TEff.pure Γ₀ _ (Tm.let₁ ((b.bsubst (Tm.upSub _)).bsubst (contSub ρ v))
      ((K.underBinder).bsubst (Tm.upSub (contSub ρ v)))) _ A
    rw [upSub_contSub, underBinder_contSub (Y := B₁)]
    exact ihb _ _ _ (hK.rename (ρ.up B₁)) _ (fun ρ' w => by
      rw [rename_comp_cont]
      exact hk _ w)
  | @let₂ n Γ e c A₁ B₁ C₁ de dc ihe ihc =>
    intro hc m Δ σ K hK k hk
    have hθ : ∀ j, HasType Σ' Γ₀ Δ (Assignment.terms σ j) (Γ.get j) := terms_typed σ
    have he' := de.toHasType.bsubst hθ
    have hc' := dc.toHasType.bsubst (upSub_typed (upSub_typed hθ A₁) B₁)
    have hM : HasType Σ' Γ₀ ((Δ.snoc A₁).snoc B₁)
        (.let₁ (c.bsubst (Tm.upSub (Tm.upSub (Assignment.terms σ)))) K.underBinder.underBinder) A :=
      .let₁ hc' hK.underBinder.underBinder
    have e1 := Equiv.bindLetPair (pureEff := TEff.pure) he' hc' hK
    have e2 := Equiv.bindPair (pureEff := TEff.pure) he' hM
    refine (Refinement.equiv (e1.trans e2)).trans
      (ihe _ σ _ (.let₂ .bv hM.underTwoBinders) _ (fun ρ v => ?_))
    generalize v = w
    cases w with
    | pair x y =>
      refine (pair_open ρ x y hM).trans ?_
      change AbortEquiv TEff.pure Γ₀ _ (Tm.let₁
        ((c.bsubst (Tm.upSub (Tm.upSub _))).bsubst (contSub₂ ρ x y))
        ((K.underBinder.underBinder).bsubst (Tm.upSub (contSub₂ ρ x y)))) _ A
      rw [upSub₂_contSub₂, underUnder_contSub₂ (X := C₁)]
      exact ihc _ _ _ (hK.rename (ρ.up C₁)) _ (fun ρ' w => by
        rw [rename_comp_cont]
        exact hk _ w)
  | @case n Γ e l r A₁ B₁ C₁ de dl dr ihe ihl ihr =>
    intro hc m Δ σ K hK k hk
    have hθ : ∀ j, HasType Σ' Γ₀ Δ (Assignment.terms σ j) (Γ.get j) := terms_typed σ
    have he' := de.toHasType.bsubst hθ
    have hl' := dl.toHasType.bsubst (upSub_typed hθ A₁)
    have hr' := dr.toHasType.bsubst (upSub_typed hθ B₁)
    have hL : HasType Σ' Γ₀ (Δ.snoc A₁) (.let₁ (l.bsubst (Tm.upSub (Assignment.terms σ)))
        K.underBinder) A := .let₁ hl' hK.underBinder
    have hR : HasType Σ' Γ₀ (Δ.snoc B₁) (.let₁ (r.bsubst (Tm.upSub (Assignment.terms σ)))
        K.underBinder) A := .let₁ hr' hK.underBinder
    have e1 := Equiv.bindLetCase (pureEff := TEff.pure) he' hl' hr' hK
    have e2 := Equiv.bindCase (pureEff := TEff.pure) he' hL hR
    refine (Refinement.equiv (e1.trans e2)).trans
      (ihe _ σ _ (.case .bv hL.underBinder hR.underBinder) _ (fun ρ v => ?_))
    generalize v = w
    cases w with
    | inl x =>
      refine (inl_open ρ x hL hR).trans ?_
      change AbortEquiv TEff.pure Γ₀ _ (Tm.let₁ ((l.bsubst (Tm.upSub _)).bsubst (contSub ρ x))
        ((K.underBinder).bsubst (Tm.upSub (contSub ρ x)))) _ A
      rw [upSub_contSub, underBinder_contSub (Y := C₁)]
      exact ihl _ _ _ (hK.rename (ρ.up C₁)) _ (fun ρ' w => by
        rw [rename_comp_cont]
        exact hk _ w)
    | inr y =>
      refine (inr_open ρ y hL hR).trans ?_
      change AbortEquiv TEff.pure Γ₀ _ (Tm.let₁ ((r.bsubst (Tm.upSub _)).bsubst (contSub ρ y))
        ((K.underBinder).bsubst (Tm.upSub (contSub ρ y)))) _ A
      rw [upSub_contSub, underBinder_contSub (Y := C₁)]
      exact ihr _ _ _ (hK.rename (ρ.up C₁)) _ (fun ρ' w => by
        rw [rename_comp_cont]
        exact hk _ w)

/-- The leaves of `normK` are the continuation's. -/
theorem normK_tleaves {A : Ty α} : ∀ {n : Nat} {Γ : BoundCtx (Ty α) n} {t : Tm Empty Σ' n}
    {X : Ty α} (d : Derivation Σ' Γ₀ Γ t X) (h : isComp t = true) {m : Nat}
    {Δ : BoundCtx (Ty α) m} (σ : Assignment Γ Δ)
    (k : {m' : Nat} → {Δ' : BoundCtx (Ty α) m'} → BoundCtx.Renaming Δ Δ' → Symbol Δ' X →
      BT Δ' A),
    (∀ {m' : Nat} {Δ' : BoundCtx (Ty α) m'} (ρ : BoundCtx.Renaming Δ Δ') (v : Symbol Δ' X),
      (k ρ v).TLeaves) → (normK d h σ k).TLeaves := by
  intro n Γ t X d
  induction d with
  | fv h => intro hc; cases hc
  | abort _ _ => intro hc; cases hc
  | bv => intro hc m Δ σ k hk; exact hk _ _
  | unit => intro hc m Δ σ k hk; exact hk _ _
  | pair => intro hc m Δ σ k hk; exact hk _ _
  | inl => intro hc m Δ σ k hk; exact hk _ _
  | inr => intro hc m Δ σ k hk; exact hk _ _
  | @op n Γ f v dv _ =>
    intro hc m Δ σ k hk
    rcases f with g | ⟨kk | u, p⟩
    · cases hc
    · exact fun s => hk _ _
    · cases u
      change Unit at p
      cases p
      change (match evalValue σ dv hc with
        | .var j _ hj => BTree.test j hj (k (.id Δ) (.inl .unit)) (k (.id Δ) (.inr .unit))).TLeaves
      generalize evalValue σ dv hc = w
      cases w with
      | var j a hj => exact ⟨hk _ _, hk _ _⟩
  | let₁ da db iha ihb =>
    intro hc m Δ σ k hk
    exact iha _ σ _ (fun ρ v => ihb _ _ _ (fun ρ' w => hk _ _))
  | let₂ de dc ihe ihc =>
    intro hc m Δ σ k hk
    refine ihe _ σ _ (fun ρ v => ?_)
    generalize v = w
    cases w with
    | pair x y => exact ihc _ _ _ (fun ρ' w => hk _ _)
  | case de dl dr ihe ihl ihr =>
    intro hc m Δ σ k hk
    refine ihe _ σ _ (fun ρ v => ?_)
    generalize v = w
    cases w with
    | inl x => exact ihl _ _ _ (fun ρ' w => hk _ _)
    | inr y => exact ihr _ _ _ (fun ρ' w => hk _ _)

/-! ## Derivable correctness of the normalizer -/

/-- **The normalizer is derivably correct**, for every derivation and
assignment. -/
theorem norm_equiv : ∀ {n : Nat} {Γ : BoundCtx (Ty α) n} {t : Tm Empty Σ' n} {A : Ty α}
    (d : Derivation Σ' Γ₀ Γ t A) {m : Nat} {Δ : BoundCtx (Ty α) m} (σ : Assignment Γ Δ),
    AbortEquiv TEff.pure Γ₀ Δ (t.bsubst (Assignment.terms σ)) (BTree.norm d σ).term A := by
  intro n Γ t A d
  induction d with
  | fv h => intro m Δ σ; exact Refinement.refl (substDer (.fv h) _ (fun i => (σ i).derivation)).toHasType
  | bv => intro m Δ σ; exact Refinement.refl (substDer .bv _ (fun i => (σ i).derivation)).toHasType
  | op da _ =>
    intro m Δ σ; exact Refinement.refl (substDer (.op da) _ (fun i => (σ i).derivation)).toHasType
  | unit => intro m Δ σ; exact Refinement.refl .unit
  | pair da db _ _ =>
    intro m Δ σ
    exact Refinement.refl (substDer (.pair da db) _ (fun i => (σ i).derivation)).toHasType
  | inl da _ =>
    intro m Δ σ
    exact Refinement.refl (substDer (.inl (B := _) da) _ (fun i => (σ i).derivation)).toHasType
  | inr db _ =>
    intro m Δ σ
    exact Refinement.refl (substDer (.inr (A := _) db) _ (fun i => (σ i).derivation)).toHasType
  | abort da _ =>
    intro m Δ σ
    exact Refinement.refl (substDer (.abort (C := _) da) _ (fun i => (σ i).derivation)).toHasType
  | @let₁ n Γ a b A B da db _ ihb =>
    intro m Δ σ
    have hθ : ∀ j, HasType Σ' Γ₀ Δ (Assignment.terms σ j) (Γ.get j) := terms_typed σ
    have hb' := db.toHasType.bsubst (upSub_typed hθ A)
    change AbortEquiv TEff.pure Γ₀ _ (Tm.let₁ (a.bsubst _) (b.bsubst (Tm.upSub _)))
      (if h : isComp a then
        normK da h σ (fun ρ v => BTree.norm db (Assignment.snoc (renameAssign σ ρ) v))
      else normLeaf (.let₁ da db) σ).term B
    by_cases h : isComp a = true
    · rw [dite_eq_left h]
      exact normK_equiv da h σ _ hb' _ (fun ρ v => by
        rw [upSub_contSub]
        exact ihb _)
    · rw [dite_eq_right h]
      exact Refinement.refl (substDer (.let₁ da db) _ (fun i => (σ i).derivation)).toHasType
  | @let₂ n Γ e c A B C de dc _ ihc =>
    intro m Δ σ
    have hθ : ∀ j, HasType Σ' Γ₀ Δ (Assignment.terms σ j) (Γ.get j) := terms_typed σ
    have he' := de.toHasType.bsubst hθ
    have hc' := dc.toHasType.bsubst (upSub_typed (upSub_typed hθ A) B)
    change AbortEquiv TEff.pure Γ₀ _ (Tm.let₂ (e.bsubst _) (c.bsubst (Tm.upSub (Tm.upSub _))))
      (if h : isComp e then
        normK de h σ (fun ρ v =>
          match v with
          | .pair x y => BTree.norm dc (Assignment.snoc (Assignment.snoc (renameAssign σ ρ) x) y))
      else normLeaf (.let₂ de dc) σ).term C
    by_cases h : isComp e = true
    · rw [dite_eq_left h]
      have e1 := Equiv.bindPair (pureEff := TEff.pure) he' hc'
      refine (Refinement.equiv e1).trans
        (normK_equiv de h σ _ (.let₂ .bv hc'.underTwoBinders) _ (fun ρ v => ?_))
      generalize v = w
      cases w with
      | pair x y =>
        refine (pair_open ρ x y hc').trans ?_
        rw [upSub₂_contSub₂]
        exact ihc _
    · rw [dite_eq_right h]
      exact Refinement.refl (substDer (.let₂ de dc) _ (fun i => (σ i).derivation)).toHasType
  | @case n Γ e l r A B C de dl dr _ ihl ihr =>
    intro m Δ σ
    have hθ : ∀ j, HasType Σ' Γ₀ Δ (Assignment.terms σ j) (Γ.get j) := terms_typed σ
    have he' := de.toHasType.bsubst hθ
    have hl' := dl.toHasType.bsubst (upSub_typed hθ A)
    have hr' := dr.toHasType.bsubst (upSub_typed hθ B)
    change AbortEquiv TEff.pure Γ₀ _ (Tm.case (e.bsubst _) (l.bsubst (Tm.upSub _)) (r.bsubst (Tm.upSub _)))
      (if h : isComp e then
        normK de h σ (fun ρ v =>
          match v with
          | .inl x => BTree.norm dl (Assignment.snoc (renameAssign σ ρ) x)
          | .inr y => BTree.norm dr (Assignment.snoc (renameAssign σ ρ) y))
      else normLeaf (.case de dl dr) σ).term C
    by_cases h : isComp e = true
    · rw [dite_eq_left h]
      have e1 := Equiv.bindCase (pureEff := TEff.pure) he' hl' hr'
      refine (Refinement.equiv e1).trans
        (normK_equiv de h σ _ (.case .bv hl'.underBinder hr'.underBinder) _ (fun ρ v => ?_))
      generalize v = w
      cases w with
      | inl x =>
        refine (inl_open ρ x hl' hr').trans ?_
        rw [upSub_contSub]
        exact ihl _
      | inr y =>
        refine (inr_open ρ y hl' hr').trans ?_
        rw [upSub_contSub]
        exact ihr _
    · rw [dite_eq_right h]
      exact Refinement.refl (substDer (.case de dl dr) _ (fun i => (σ i).derivation)).toHasType

/-! ## Test-free leaves on the fragment -/

/-- **On the fragment, every leaf of the normal form is test-free.** -/
theorem norm_tleaves : ∀ {n : Nat} {Γ : BoundCtx (Ty α) n} {t : Tm Empty Σ' n} {A : Ty α}
    (d : Derivation Σ' Γ₀ Γ t A), Frag t → ∀ {m : Nat} {Δ : BoundCtx (Ty α) m}
    (σ : Assignment Γ Δ), (BTree.norm d σ).TLeaves := by
  intro n Γ t A d
  induction d with
  | fv h => intro hF m Δ σ; exact normLeaf_tl (.fv h) σ hF
  | bv => intro hF m Δ σ; exact normLeaf_tl .bv σ hF
  | op da _ => intro hF m Δ σ; exact normLeaf_tl (.op da) σ hF
  | unit => intro hF m Δ σ; exact normLeaf_tl .unit σ hF
  | pair da db _ _ => intro hF m Δ σ; exact normLeaf_tl (.pair da db) σ hF
  | inl da _ => intro hF m Δ σ; exact normLeaf_tl (.inl (B := _) da) σ hF
  | inr db _ => intro hF m Δ σ; exact normLeaf_tl (.inr (A := _) db) σ hF
  | abort da _ => intro hF m Δ σ; exact normLeaf_tl (.abort (C := _) da) σ hF
  | @let₁ n Γ a b A B da db _ ihb =>
    intro hF m Δ σ
    change (if h : isComp a then
        normK da h σ (fun ρ v => BTree.norm db (Assignment.snoc (renameAssign σ ρ) v))
      else normLeaf (.let₁ da db) σ).TLeaves
    simp only [Frag] at hF
    by_cases h : isComp a = true
    · rw [dite_eq_left h]
      rw [ite_eq_left h] at hF
      exact normK_tleaves da h σ _ (fun ρ v => ihb hF _)
    · rw [dite_eq_right h]
      rw [ite_eq_right h] at hF
      exact normLeaf_tl (.let₁ da db) σ hF
  | @let₂ n Γ e c A B C de dc _ ihc =>
    intro hF m Δ σ
    change (if h : isComp e then
        normK de h σ (fun ρ v =>
          match v with
          | .pair x y => BTree.norm dc (Assignment.snoc (Assignment.snoc (renameAssign σ ρ) x) y))
      else normLeaf (.let₂ de dc) σ).TLeaves
    simp only [Frag] at hF
    by_cases h : isComp e = true
    · rw [dite_eq_left h]
      rw [ite_eq_left h] at hF
      refine normK_tleaves de h σ _ (fun ρ v => ?_)
      generalize v = w
      cases w with
      | pair x y => exact ihc hF _
    · rw [dite_eq_right h]
      rw [ite_eq_right h] at hF
      exact normLeaf_tl (.let₂ de dc) σ hF
  | @case n Γ e l r A B C de dl dr _ ihl ihr =>
    intro hF m Δ σ
    change (if h : isComp e then
        normK de h σ (fun ρ v =>
          match v with
          | .inl x => BTree.norm dl (Assignment.snoc (renameAssign σ ρ) x)
          | .inr y => BTree.norm dr (Assignment.snoc (renameAssign σ ρ) y))
      else normLeaf (.case de dl dr) σ).TLeaves
    simp only [Frag] at hF
    by_cases h : isComp e = true
    · rw [dite_eq_left h]
      rw [ite_eq_left h] at hF
      refine normK_tleaves de h σ _ (fun ρ v => ?_)
      generalize v = w
      cases w with
      | inl x => exact ihl hF.1 _
      | inr y => exact ihr hF.2 _
    · rw [dite_eq_right h]
      rw [ite_eq_right h] at hF
      exact normLeaf_tl (.case de dl dr) σ hF

/-! ## Test-free terms are in the fragment -/

theorem frag_of_tfree : ∀ {n : Nat} (t : Tm Empty Σ' n), TFree t → Frag t
  | _, .fv _, h => h
  | _, .bv _, h => h
  | _, .unit, h => h
  | _, .op _ _, h => h
  | _, .pair _ _, h => h
  | _, .inl _, h => h
  | _, .inr _, h => h
  | _, .abort _, h => h
  | _, .let₁ a b, h => by
    simp only [Frag]
    split
    · exact frag_of_tfree b h.2
    · exact h
  | _, .let₂ e c, h => by
    simp only [Frag]
    split
    · exact frag_of_tfree c h.2
    · exact h
  | _, .case e l r, h => by
    simp only [Frag]
    split
    · exact ⟨frag_of_tfree l h.2.1, frag_of_tfree r h.2.2⟩
    · exact h

/-! ## Identity assignments -/

theorem slotSym_term {n : Nat} {Γ : BoundCtx (Ty α) n} (i : Fin n) :
    ∀ (X : Ty α) (h : Γ.get i = X) (hx : ∃ a, X = .base a),
      ((slotSym i X h hx).term : Tm Empty Σ' n) = .bv i
  | .base _, _, _ => rfl
  | .unit, _, hx => by obtain ⟨_, h⟩ := hx; cases h
  | .empty, _, hx => by obtain ⟨_, h⟩ := hx; cases h
  | .product _ _, _, hx => by obtain ⟨_, h⟩ := hx; cases h
  | .coprod _ _, _, hx => by obtain ⟨_, h⟩ := hx; cases h

theorem atomAssign_term {n : Nat} {Γ : BoundCtx (Ty α) n} (hΓ : Atomic Γ) (i : Fin n) :
    ((atomAssign hΓ i).term : Tm Empty Σ' n) = .bv i :=
  slotSym_term i _ rfl _

theorem terms_id {n : Nat} {Γ : BoundCtx (Ty α) n} (σ : Assignment Γ Γ)
    (hσ : ∀ i, ((σ i).term : Tm Empty Σ' n) = .bv i) (t : Tm Empty Σ' n) :
    t.bsubst (Assignment.terms σ) = t :=
  (Tm.bsubst_congr hσ t).trans (Tm.bsubst_id t)

theorem upSub_terms_id {n : Nat} {Γ : BoundCtx (Ty α) n} (σ : Assignment Γ Γ)
    (hσ : ∀ i, ((σ i).term : Tm Empty Σ' n) = .bv i) (t : Tm Empty Σ' (n + 1)) :
    t.bsubst (Tm.upSub (Assignment.terms σ)) = t := by
  refine (Tm.bsubst_congr (fun j => ?_) t).trans (Tm.bsubst_id t)
  cases j using Fin.cases with
  | zero => rfl
  | succ i => exact congrArg Tm.lift (hσ i)

/-- Under an identity assignment, the normal form of a fragment term is a tree
with test-free leaves, derivably equal to the term. -/
theorem norm_spec {n : Nat} {Γ : BoundCtx (Ty α) n} {t : Tm Empty Σ' n} {A : Ty α}
    (d : Derivation Σ' Γ₀ Γ t A) (hF : Frag t) (σ : Assignment Γ Γ)
    (hσ : ∀ i, ((σ i).term : Tm Empty Σ' n) = .bv i) :
    (BTree.norm d σ).TLeaves ∧ AbortEquiv TEff.pure Γ₀ Γ t (BTree.norm d σ).term A := by
  have e := norm_equiv d σ
  rw [terms_id σ hσ] at e
  exact ⟨norm_tleaves d hF σ, e⟩

/-- At each shape of a composite newest slot, the normal form of the opening. -/
theorem norm_open {n : Nat} {Γ : BoundCtx (Ty α) n} {X A : Ty α} {t : Tm Empty Σ' (n + 1)}
    (d : Derivation Σ' Γ₀ (Γ.snoc X) t A) (σ : Assignment Γ Γ)
    (hσ : ∀ i, ((σ i).term : Tm Empty Σ' n) = .bv i) (s : Shape X) :
    AbortEquiv TEff.pure Γ₀ (s.extend Γ).2 (s.open Γ t) (BTree.norm d (openAssign σ s)).term A := by
  have e := norm_equiv d (openAssign σ s)
  rwa [← open_bsubst, upSub_terms_id σ hσ] at e

variable [∀ k, Preorder (P k)]

local notation "Qd" => Ordered.caseTheory (tTheory (G := G) (gsrc := gsrc) (gtrg := gtrg)
  (K := K) (P := P) (src := src) (trg := trg) (a₀ := a₀))

/-! ## Composition with the iffs -/

theorem refine_iff_of_abortEquiv {n : Nat} {Γ : BoundCtx (Ty α) n} {t t' u u' : Tm Empty Σ' n}
    {A : Ty α} (ht : AbortEquiv TEff.pure Γ₀ Γ t t' A) (hu : AbortEquiv TEff.pure Γ₀ Γ u u' A) :
    Refinement TEff.pure Γ₀ Qd Γ t u A ↔ Refinement TEff.pure Γ₀ Qd Γ t' u' A :=
  ⟨fun h => (PreProdProofs.refine_of_abortEquiv_at seq_test (AbortEquiv.symm ht)).trans
      (h.trans (PreProdProofs.refine_of_abortEquiv_at seq_test hu)),
    fun h => (PreProdProofs.refine_of_abortEquiv_at seq_test ht).trans
      (h.trans (PreProdProofs.refine_of_abortEquiv_at seq_test (AbortEquiv.symm hu)))⟩

/-- **Fragment terms are compared through their normal forms.** -/
theorem frag_iff_norm {n : Nat} {Γ : BoundCtx (Ty α) n} {t u : Tm Empty Σ' n} {A : Ty α}
    (d : Derivation Σ' Γ₀ Γ t A) (e : Derivation Σ' Γ₀ Γ u A) (σ : Assignment Γ Γ)
    (hσ : ∀ i, ((σ i).term : Tm Empty Σ' n) = .bv i) :
    Refinement TEff.pure Γ₀ Qd Γ t u A ↔
      Refinement TEff.pure Γ₀ Qd Γ (BTree.norm d σ).term (BTree.norm e σ).term A := by
  have et := norm_equiv d σ
  have eu := norm_equiv e σ
  rw [terms_id σ hσ] at et eu
  exact refine_iff_of_abortEquiv et eu

/-- **Readback of fragment terms at an atomic context**, with no supplied tree. -/
theorem frag_refine {n : Nat} {Γ : BoundCtx (Ty α) n} {t u : Tm Empty Σ' n} {A : Ty α}
    (hΓ : Atomic Γ) (d : Derivation Σ' Γ₀ Γ t A) (e : Derivation Σ' Γ₀ Γ u A) (hd : Frag t)
    (he : Frag u)
    (h : ∀ δ : Code Σ' → Bool, Tagged.outcomes (trun δ d (codeEnv hΓ)) ⊆
      Tagged.outcomes (trun δ e (codeEnv hΓ))) :
    Refinement TEff.pure Γ₀ Qd Γ t u A := by
  obtain ⟨hT, et⟩ := norm_spec d hd (atomAssign hΓ) (atomAssign_term hΓ)
  obtain ⟨hU, eu⟩ := norm_spec e he (atomAssign hΓ) (atomAssign_term hΓ)
  refine (refine_iff_of_abortEquiv et eu).mpr (btree_refine hΓ _ _ hT hU (fun δ => ?_))
  rw [← trun_of_abortEquiv δ d _ et, ← trun_of_abortEquiv δ e _ eu]
  exact h δ

/-- The plan of one composite slot whose witnesses are the normal forms of the
openings. -/
def fragSlotPlan {n : Nat} {Γ : BoundCtx (Ty α) n} {X A : Ty α} (hΓ : Atomic Γ)
    {t u : Tm Empty Σ' (n + 1)} (d : Derivation Σ' Γ₀ (Γ.snoc X) t A)
    (e : Derivation Σ' Γ₀ (Γ.snoc X) u A) (hd : Frag t) (he : Frag u) :
    CPlan G gsrc gtrg K P src trg a₀ A (Γ.snoc X) t u :=
  slotPlan hΓ (fun s => BTree.norm d (openAssign (atomAssign hΓ) s))
    (fun s => BTree.norm e (openAssign (atomAssign hΓ) s))
    (fun _ => norm_tleaves d hd _) (fun _ => norm_tleaves e he _)
    (norm_open d (atomAssign hΓ) (atomAssign_term hΓ))
    (norm_open e (atomAssign hΓ) (atomAssign_term hΓ))

theorem frag_slot_iff_norm {n : Nat} {Γ : BoundCtx (Ty α) n} {X A : Ty α} (hΓ : Atomic Γ)
    {t u : Tm Empty Σ' (n + 1)} (d : Derivation Σ' Γ₀ (Γ.snoc X) t A)
    (e : Derivation Σ' Γ₀ (Γ.snoc X) u A) (hd : Frag t) (he : Frag u) :
    Refinement TEff.pure Γ₀ Qd (Γ.snoc X) t u A ↔
      ∀ s : Shape X, Refinement TEff.pure Γ₀ Qd (s.extend Γ).2
        (BTree.norm d (openAssign (atomAssign hΓ) s)).term
        (BTree.norm e (openAssign (atomAssign hΓ) s)).term A :=
  slot_iff hΓ d e _ _ (fun _ => norm_tleaves d hd _) (fun _ => norm_tleaves e he _)
    (norm_open d (atomAssign hΓ) (atomAssign_term hΓ))
    (norm_open e (atomAssign hΓ) (atomAssign_term hΓ))

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestProofs
