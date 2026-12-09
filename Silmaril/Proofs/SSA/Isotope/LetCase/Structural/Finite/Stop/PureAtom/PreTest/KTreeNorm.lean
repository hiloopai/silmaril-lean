module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.KTree.Norm.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.KTreeRead
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.BTreeNorm
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreProd.Expand

/-! # Proofs: the keyed normalizer

The proofs of `BTreeNorm`, over symbolic values with generator applications:

- `genValue_equiv`: a generator application is the tuple of its leaf
  projections (`PreProdProofs.tuple_proj_equiv`);
- one step on a symbolic operand (`value_stepK`, `req_stepK`, `test_stepK`):
  let beta at a value; at a request or a test, shape extensionality against
  the built body, the test keyed by the **symbolic atom** of its operand;
- `normKK_equiv`: a recognized computation followed by a continuation is
  derivably `normKK`: an operation's operand first (`bindOp`), a pair's
  components left to right (pair eta, pair beta), an injection's payload first
  (case eta, case beta), then the step; let associativity and the commuting
  conversions at `let`, `let₂`, `case`;
- `knorm_equiv`, `knorm_tleaves`: the normal form of **every** typed term is
  derivably the substituted term, and its leaves are symbolic values;
- `kterm_refine`: composition with the keyed readback (`ktree_read`).
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestProofs

open LocallyNameless (AbortEquiv Derivation Equiv HasType Pure Refinement Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open PreProd (PrSig PTy)
open PreTest

set_option backward.isDefEq.respectTransparency false

variable {α : Type} {K : Type} {G : Type} {gsrc : G → Ty α} {gtrg : G → PTy α} {P : K → Type}
  {src trg : K → Ty α} {a₀ : α}

local notation "Σ'" => TSig G gsrc gtrg K P src trg a₀
local notation "KT" => KTree G gsrc gtrg K P src trg a₀

/-! ## Symbolic values with generator applications -/

section FSubst

variable {n m : Nat} {Γ : BoundCtx (Ty α) n} {Δ : BoundCtx (Ty α) m}

theorem free_typed {A : Ty α} (v : Free Σ' false Δ A) : HasType Σ' Γ₀ Δ v.term A :=
  v.derivation.toHasType

theorem tupleFree_term : ∀ (T : PTy α) (leaf : (a : α) → LeafPath T.ty a → Free Σ' false Δ (.base a)),
    ((tupleFree T leaf).term : Tm Empty Σ' m) = PreProd.tupleTm T (fun a p => (leaf a p).term)
  | .atom _, _ => rfl
  | .unit, _ => rfl
  | .pair A B, _ => congrArg₂ Tm.pair (tupleFree_term A _) (tupleFree_term B _)

/-- **A generator application is derivably the tuple of its leaf
projections.** -/
theorem genValue_equiv (g : G) (x : Free Σ' false Δ (gsrc g)) :
    Equiv TEff.pure Γ₀ Δ (.op (PrSig.gen g : Σ') x.term) (genValue g x).term (gtrg g).ty := by
  rw [genValue, tupleFree_term]
  exact PreProdProofs.tuple_proj_equiv (gtrg g) (.op rfl (free_pureT x))
    (.op (f := (PrSig.gen g : Σ')) (free_typed x))

theorem fterms_typed (σ : FAssign Σ' Γ Δ) :
    ∀ j, HasType Σ' Γ₀ Δ (FAssign.terms σ j) (Γ.get j) := fun j => free_typed (σ j)

end FSubst

/-! ## Opening continuations -/

section Cont

variable {m k : Nat} {Δ : BoundCtx (Ty α) m} {Δ' : BoundCtx (Ty α) k}

/-- A continuation's newest slot at a value, its older slots renamed. -/
abbrev contF {X : Ty α} (ρ : BoundCtx.Renaming Δ Δ') (v : Free Σ' false Δ' X) :
    Fin (m + 1) → Tm Empty Σ' k :=
  Fin.cases v.term (fun i => .bv (ρ.toFun i))

/-- The two newest slots at two values, the older slots renamed. -/
abbrev contF₂ {A B : Ty α} (ρ : BoundCtx.Renaming Δ Δ') (x : Free Σ' false Δ' A)
    (y : Free Σ' false Δ' B) : Fin (m + 2) → Tm Empty Σ' k :=
  Fin.cases y.term (Fin.cases x.term (fun i => .bv (ρ.toFun i)))

theorem contF_typed {X : Ty α} (ρ : BoundCtx.Renaming Δ Δ') (v : Free Σ' false Δ' X) :
    ∀ j, HasType Σ' Γ₀ Δ' (contF ρ v j) ((Δ.snoc X).get j) := fun j => by
  cases j using Fin.cases with
  | zero => exact free_typed v
  | succ i => exact (ρ.typed i) ▸ .bv

theorem upSub_contF {n : Nat} {Γ : BoundCtx (Ty α) n} {X : Ty α} (σ : FAssign Σ' Γ Δ)
    (ρ : BoundCtx.Renaming Δ Δ') (v : Free Σ' false Δ' X) (b : Tm Empty Σ' (n + 1)) :
    (b.bsubst (Tm.upSub (FAssign.terms σ))).bsubst (contF ρ v) =
      b.bsubst (FAssign.terms (FAssign.snoc (FAssign.rename σ ρ) v)) := by
  rw [Tm.bsubst_comp]
  apply Tm.bsubst_congr
  intro j
  cases j using Fin.cases with
  | zero => rfl
  | succ i =>
    change (Tm.lift ((σ i).term)).bsubst _ = ((σ i).rename ρ).term
    rw [MixedProofs.Free.rename_term, Tm.lift, Tm.bsubst_rename, ← Tm.bsubst_bv_eq_rename]
    rfl

theorem upSub₂_contF₂ {n : Nat} {Γ : BoundCtx (Ty α) n} {A B : Ty α} (σ : FAssign Σ' Γ Δ)
    (ρ : BoundCtx.Renaming Δ Δ') (x : Free Σ' false Δ' A) (y : Free Σ' false Δ' B) (c : Tm Empty Σ' (n + 2)) :
    (c.bsubst (Tm.upSub (Tm.upSub (FAssign.terms σ)))).bsubst (contF₂ ρ x y) =
      c.bsubst (FAssign.terms
        (FAssign.snoc (FAssign.snoc (FAssign.rename σ ρ) x) y)) := by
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
      rw [MixedProofs.Free.rename_term, Tm.lift, Tm.lift, Tm.bsubst_rename, Tm.bsubst_rename,
        ← Tm.bsubst_bv_eq_rename]
      rfl

theorem underBinder_contF {X Y : Ty α} (ρ : BoundCtx.Renaming Δ Δ') (v : Free Σ' false Δ' X)
    (L : Tm Empty Σ' (m + 1)) :
    (L.underBinder).bsubst (Tm.upSub (contF ρ v)) = L.rename (ρ.up Y).toFun := by
  rw [Tm.underBinder, Tm.bsubst_rename, ← Tm.bsubst_bv_eq_rename]
  apply Tm.bsubst_congr
  intro j
  cases j using Fin.cases <;> rfl

theorem underTwo_contF {X A B : Ty α} (ρ : BoundCtx.Renaming Δ Δ') (v : Free Σ' false Δ' X)
    (M : Tm Empty Σ' (m + 2)) :
    (M.underTwoBinders).bsubst (Tm.upSub (Tm.upSub (contF ρ v))) =
      M.rename ((ρ.up A).up B).toFun := by
  rw [Tm.underTwoBinders, Tm.bsubst_rename, ← Tm.bsubst_bv_eq_rename]
  apply Tm.bsubst_congr
  intro j
  cases j using Fin.cases with
  | zero => rfl
  | succ j => cases j using Fin.cases <;> rfl

theorem underUnder_contF₂ {A B X : Ty α} (ρ : BoundCtx.Renaming Δ Δ') (x : Free Σ' false Δ' A)
    (y : Free Σ' false Δ' B) (K : Tm Empty Σ' (m + 1)) :
    (K.underBinder.underBinder).bsubst (Tm.upSub (contF₂ ρ x y)) =
      K.rename (ρ.up X).toFun := by
  rw [Tm.underBinder, Tm.underBinder, Tm.rename_comp, Tm.bsubst_rename,
    ← Tm.bsubst_bv_eq_rename]
  apply Tm.bsubst_congr
  intro j
  cases j using Fin.cases <;> rfl

theorem rename_up_instF {A : Ty α} (ρ : BoundCtx.Renaming Δ Δ') (x : Free Σ' false Δ' A)
    (L : Tm Empty Σ' (m + 1)) :
    (L.rename (ρ.up A).toFun).instantiate x.term = L.bsubst (contF ρ x) := by
  rw [Tm.instantiate, Tm.bsubst_rename]
  apply Tm.bsubst_congr
  intro j
  cases j using Fin.cases <;> rfl

theorem rename_up₂_instF {A B : Ty α} (ρ : BoundCtx.Renaming Δ Δ') (x : Free Σ' false Δ' A)
    (y : Free Σ' false Δ' B) (M : Tm Empty Σ' (m + 2)) :
    (M.rename ((ρ.up A).up B).toFun).bsubst (Fin.cases y.term (Fin.cases x.term Tm.bv)) =
      M.bsubst (contF₂ ρ x y) := by
  rw [Tm.bsubst_rename]
  apply Tm.bsubst_congr
  intro j
  cases j using Fin.cases with
  | zero => rfl
  | succ j => cases j using Fin.cases <;> rfl

theorem rename_comp_contF {X : Ty α} {k' : Nat} {Δ'' : BoundCtx (Ty α) k'}
    (ρ : BoundCtx.Renaming Δ Δ') (ρ' : BoundCtx.Renaming Δ' Δ'') (w : Free Σ' false Δ'' X)
    (K : Tm Empty Σ' (m + 1)) :
    (K.rename (ρ.up X).toFun).bsubst (contF ρ' w) = K.bsubst (contF (ρ.comp ρ') w) := by
  rw [Tm.bsubst_rename]
  apply Tm.bsubst_congr
  intro j
  cases j using Fin.cases <;> rfl

/-- **Opening a `let₂` continuation at a pair value.** -/
theorem pair_openF {A B C : Ty α} (ρ : BoundCtx.Renaming Δ Δ') (x : Free Σ' false Δ' A)
    (y : Free Σ' false Δ' B) {M : Tm Empty Σ' (m + 2)} (hM : HasType Σ' Γ₀ ((Δ.snoc A).snoc B) M C) :
    AbortEquiv TEff.pure Γ₀ Δ'
      ((Tm.let₂ (.bv 0) M.underTwoBinders).bsubst (contF (X := .product A B) ρ (.pair x y)))
      (M.bsubst (contF₂ ρ x y)) C := by
  change AbortEquiv TEff.pure Γ₀ _ (Tm.let₂ (Tm.pair x.term y.term)
    ((M.underTwoBinders).bsubst (Tm.upSub (Tm.upSub (contF ρ (.pair x y)))))) _ C
  rw [underTwo_contF (A := A) (B := B)]
  have hx := free_typed x
  have hy := free_typed y
  have hMρ := hM.rename ((ρ.up A).up B)
  have e1 := Equiv.pairBeta (pureEff := TEff.pure) hx hy hMρ
  have e2 := Equiv.letBeta (pureEff := TEff.pure) (free_pureT x) hx (.let₁ hy.lift hMρ)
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
  have e3 := Equiv.letBeta (pureEff := TEff.pure) (free_pureT y) hy
    (hMρ.bsubst (upSub_typed hcases B))
  rw [inst_upSub, rename_up₂_instF] at e3
  exact .equiv (e1.trans (e2.trans e3))

/-- **Opening a `case` continuation at a left injection.** -/
theorem inl_openF {A B C : Ty α} (ρ : BoundCtx.Renaming Δ Δ') (x : Free Σ' false Δ' A)
    {L R : Tm Empty Σ' (m + 1)} (hL : HasType Σ' Γ₀ (Δ.snoc A) L C)
    (hR : HasType Σ' Γ₀ (Δ.snoc B) R C) :
    AbortEquiv TEff.pure Γ₀ Δ'
      ((Tm.case (.bv 0) L.underBinder R.underBinder).bsubst
        (contF (X := .coprod A B) ρ (.inl x)))
      (L.bsubst (contF ρ x)) C := by
  change AbortEquiv TEff.pure Γ₀ _ (Tm.case (Tm.inl x.term)
    ((L.underBinder).bsubst (Tm.upSub (contF ρ (.inl x))))
    ((R.underBinder).bsubst (Tm.upSub (contF ρ (.inl x))))) _ C
  rw [underBinder_contF (Y := A), underBinder_contF (Y := B)]
  have hx := free_typed x
  have e1 := Equiv.caseBetaL (pureEff := TEff.pure) hx (hL.rename (ρ.up A)) (hR.rename (ρ.up B))
  have e2 := Equiv.letBeta (pureEff := TEff.pure) (free_pureT x) hx (hL.rename (ρ.up A))
  rw [rename_up_instF] at e2
  exact .equiv (e1.trans e2)

/-- **Opening a `case` continuation at a right injection.** -/
theorem inr_openF {A B C : Ty α} (ρ : BoundCtx.Renaming Δ Δ') (y : Free Σ' false Δ' B)
    {L R : Tm Empty Σ' (m + 1)} (hL : HasType Σ' Γ₀ (Δ.snoc A) L C)
    (hR : HasType Σ' Γ₀ (Δ.snoc B) R C) :
    AbortEquiv TEff.pure Γ₀ Δ'
      ((Tm.case (.bv 0) L.underBinder R.underBinder).bsubst
        (contF (X := .coprod A B) ρ (.inr y)))
      (R.bsubst (contF ρ y)) C := by
  change AbortEquiv TEff.pure Γ₀ _ (Tm.case (Tm.inr y.term)
    ((L.underBinder).bsubst (Tm.upSub (contF ρ (.inr y))))
    ((R.underBinder).bsubst (Tm.upSub (contF ρ (.inr y))))) _ C
  rw [underBinder_contF (Y := A), underBinder_contF (Y := B)]
  have hy := free_typed y
  have e1 := Equiv.caseBetaR (pureEff := TEff.pure) hy (hL.rename (ρ.up A)) (hR.rename (ρ.up B))
  have e2 := Equiv.letBeta (pureEff := TEff.pure) (free_pureT y) hy (hR.rename (ρ.up B))
  rw [rename_up_instF] at e2
  exact .equiv (e1.trans e2)

/-- A lifted substituted term at a continuation's opening: the assignment
renamed. -/
theorem lift_contF {n : Nat} {Γ : BoundCtx (Ty α) n} {X : Ty α} (σ : FAssign Σ' Γ Δ)
    (ρ : BoundCtx.Renaming Δ Δ') (x : Free Σ' false Δ' X) (b : Tm Empty Σ' n) :
    (Tm.lift (b.bsubst (FAssign.terms σ))).bsubst (contF ρ x) =
      b.bsubst (FAssign.terms (FAssign.rename σ ρ)) := by
  rw [Tm.lift, Tm.bsubst_rename, Tm.bsubst_comp]
  apply Tm.bsubst_congr
  intro i
  change ((σ i).term).bsubst (fun j => Tm.bv (ρ.toFun j)) = ((σ i).rename ρ).term
  rw [MixedProofs.Free.rename_term, Tm.bsubst_bv_eq_rename]

/-- Two successive openings: the inner value renamed by the outer renaming. -/
theorem upSub_contF_contF {X Y : Ty α} {k' : Nat} {Δ'' : BoundCtx (Ty α) k'}
    (ρ : BoundCtx.Renaming Δ Δ') (x : Free Σ' false Δ' X) (ρ' : BoundCtx.Renaming Δ' Δ'')
    (y : Free Σ' false Δ'' Y) (T : Tm Empty Σ' (m + 2)) :
    (T.bsubst (Tm.upSub (contF ρ x))).bsubst (contF ρ' y) =
      T.bsubst (contF₂ (ρ.comp ρ') (x.rename ρ') y) := by
  rw [Tm.bsubst_comp]
  apply Tm.bsubst_congr
  intro j
  cases j using Fin.cases with
  | zero => rfl
  | succ j =>
    cases j using Fin.cases with
    | zero =>
      change (Tm.lift x.term).bsubst (contF ρ' y) = (x.rename ρ').term
      rw [Tm.lift, Tm.bsubst_rename, MixedProofs.Free.rename_term, ← Tm.bsubst_bv_eq_rename]
      rfl
    | succ i => rfl

end Cont

/-- **Sequencing with a built body**: a computation followed by a continuation
whose openings at every shape are the trees `C s` is derivably the
computation followed by the body built from `C`. -/
theorem seq_builtK {m : Nat} {Δ : BoundCtx (Ty α) m} {X A : Ty α} {e : Tm Empty Σ' m}
    (he : HasType Σ' Γ₀ Δ e X) {K : Tm Empty Σ' (m + 1)} (hK : HasType Σ' Γ₀ (Δ.snoc X) K A)
    (C : (s : Shape X) → KT (s.extend Δ).2 A)
    (hC : ∀ s, AbortEquiv TEff.pure Γ₀ (s.extend Δ).2 (s.open Δ K) (C s).term A) :
    AbortEquiv TEff.pure Γ₀ Δ (.let₁ e K)
      (.let₁ e (elimAt X (Δ.snoc X) 0 (fun s => (C s).term.rename (BTree.contRen s).toFun))) A :=
  Refinement.let₁ (Refinement.refl he) (MixedProofs.shape_ext_at X hK
    (elimAt_hasType X (Δ.snoc X) 0 rfl (fun s => (C s).termDer.toHasType.rename (BTree.contRen s)))
    (fun s => (hC s).trans (.equiv (open_built (fun s => (C s).term)
      (fun s => (C s).termDer.toHasType) s).symm)))

/-! ## One step on a symbolic operand -/

section Step

variable {A : Ty α} {m m' : Nat} {Δ : BoundCtx (Ty α) m} {Δ' : BoundCtx (Ty α) m'}

/-- **A value step**: a bound term derivably equal to a symbolic value continues
with it, at any renaming of the continuation. -/
theorem value_stepK {X : Ty α} (K : Tm Empty Σ' (m + 1)) (hK : HasType Σ' Γ₀ (Δ.snoc X) K A)
    (k : {m'' : Nat} → {Δ'' : BoundCtx (Ty α) m''} → BoundCtx.Renaming Δ Δ'' →
      Free Σ' false Δ'' X → KT Δ'' A)
    (hk : ∀ {m'' : Nat} {Δ'' : BoundCtx (Ty α) m''} (ρ : BoundCtx.Renaming Δ Δ'')
      (v : Free Σ' false Δ'' X), AbortEquiv TEff.pure Γ₀ Δ'' (K.bsubst (contF ρ v)) (k ρ v).term A)
    (ρ : BoundCtx.Renaming Δ Δ') (M : Tm Empty Σ' m') (V : Free Σ' false Δ' X)
    (hM : Equiv TEff.pure Γ₀ Δ' M V.term X) :
    AbortEquiv TEff.pure Γ₀ Δ' (.let₁ M (K.rename (ρ.up X).toFun)) (k ρ V).term A := by
  have e := Equiv.letBeta (pureEff := TEff.pure) (free_pureT V) (free_typed V) (hK.rename (ρ.up X))
  rw [rename_up_instF] at e
  exact (Refinement.equiv ((Equiv.let₁ hM (.refl (hK.rename (ρ.up X)))).trans e)).trans (hk ρ V)

/-- **A request step** on a symbolic operand. -/
theorem req_stepK (kk : K) (p : P kk) (K' : Tm Empty Σ' (m + 1))
    (hK : HasType Σ' Γ₀ (Δ.snoc (trg kk)) K' A)
    (k : {m'' : Nat} → {Δ'' : BoundCtx (Ty α) m''} → BoundCtx.Renaming Δ Δ'' →
      Free Σ' false Δ'' (trg kk) → KT Δ'' A)
    (hk : ∀ {m'' : Nat} {Δ'' : BoundCtx (Ty α) m''} (ρ : BoundCtx.Renaming Δ Δ'')
      (v : Free Σ' false Δ'' (trg kk)),
      AbortEquiv TEff.pure Γ₀ Δ'' (K'.bsubst (contF ρ v)) (k ρ v).term A)
    (ρ : BoundCtx.Renaming Δ Δ') (x : Free Σ' false Δ' (src kk)) :
    AbortEquiv TEff.pure Γ₀ Δ' (.let₁ (.op (TSig.eprim kk p) x.term)
      (K'.rename (ρ.up (trg kk)).toFun))
      (KTree.req kk p x (fun s => k (ρ.comp (s.weaken Δ')) (Free.ofSymbol (s.symbol Δ')))).term A := by
  have hop := HasType.op (Φ := Σ') (Γ := Γ₀) (f := (TSig.eprim kk p : Σ')) (free_typed x)
  exact seq_builtK hop (hK.rename (ρ.up (trg kk)))
    (fun s => k (ρ.comp (s.weaken Δ')) (Free.ofSymbol (s.symbol Δ'))) (fun s => by
      have e : (Free.ofSymbol (Φ := Σ') (pe := false) (s.symbol Δ')).term = (s.symbol Δ').term :=
        MixedProofs.ofSymbol_term _
      rw [Shape.open, ← e]
      have := hk (ρ.comp (s.weaken Δ')) (Free.ofSymbol (s.symbol Δ'))
      rw [← rename_comp_contF] at this
      exact this)

/-- **A test step** on a symbolic atom: the test node keyed by it. -/
theorem test_stepK (K' : Tm Empty Σ' (m + 1))
    (hK : HasType Σ' Γ₀ (Δ.snoc (.coprod .unit .unit)) K' A)
    (k : {m'' : Nat} → {Δ'' : BoundCtx (Ty α) m''} → BoundCtx.Renaming Δ Δ'' →
      Free Σ' false Δ'' (.coprod .unit .unit) → KT Δ'' A)
    (hk : ∀ {m'' : Nat} {Δ'' : BoundCtx (Ty α) m''} (ρ : BoundCtx.Renaming Δ Δ'')
      (v : Free Σ' false Δ'' (.coprod .unit .unit)),
      AbortEquiv TEff.pure Γ₀ Δ'' (K'.bsubst (contF ρ v)) (k ρ v).term A)
    (ρ : BoundCtx.Renaming Δ Δ') (x : Free Σ' false Δ' (.base a₀)) :
    AbortEquiv TEff.pure Γ₀ Δ' (.let₁ (.op TSig.test x.term)
      (K'.rename (ρ.up (.coprod .unit .unit)).toFun))
      (KTree.test x (k ρ (.inl .unit)) (k ρ (.inr .unit))).term A := by
  have he := keyTest_typed x
  have sb := seq_builtK he (hK.rename (ρ.up _))
    (fun s => k (ρ.comp (s.weaken Δ')) (Free.ofSymbol (s.symbol Δ'))) (fun s => by
      have e : (Free.ofSymbol (Φ := Σ') (pe := false) (s.symbol Δ')).term = (s.symbol Δ').term :=
        MixedProofs.ofSymbol_term _
      rw [Shape.open, ← e]
      have := hk (ρ.comp (s.weaken Δ')) (Free.ofSymbol (s.symbol Δ'))
      rw [← rename_comp_contF] at this
      exact this)
  have hl := (k ρ (.inl .unit)).termDer.toHasType.lift (B := .unit)
  have hr := (k ρ (.inr .unit)).termDer.toHasType.lift (B := .unit)
  have bc := Equiv.bindCase (pureEff := TEff.pure) he hl hr
  refine sb.trans (AbortEquiv.symm (Refinement.equiv ?_))
  have hu : ∀ (T : KT Δ' A), (T.term.lift).underBinder = T.term.rename
      (fun i => i.succ.succ : Fin m' → Fin (m' + 2)) := fun T => by
    rw [Tm.underBinder, Tm.lift, Tm.rename_comp]
    rfl
  rw [hu, hu] at bc
  exact bc

end Step

/-! ## Derivable correctness of the continuation normalizer -/

/-- **`normKK` is derivably the computation followed by its continuation.** -/
theorem normKK_equiv {A : Ty α} : ∀ {n : Nat} {Γ : BoundCtx (Ty α) n} {t : Tm Empty Σ' n}
    {X : Ty α} (d : Derivation Σ' Γ₀ Γ t X) {m : Nat}
    {Δ : BoundCtx (Ty α) m} (σ : FAssign Σ' Γ Δ) (K : Tm Empty Σ' (m + 1)),
    HasType Σ' Γ₀ (Δ.snoc X) K A →
    ∀ (k : {m' : Nat} → {Δ' : BoundCtx (Ty α) m'} → BoundCtx.Renaming Δ Δ' → Free Σ' false Δ' X →
      KT Δ' A),
    (∀ {m' : Nat} {Δ' : BoundCtx (Ty α) m'} (ρ : BoundCtx.Renaming Δ Δ') (v : Free Σ' false Δ' X),
      AbortEquiv TEff.pure Γ₀ Δ' (K.bsubst (contF ρ v)) (k ρ v).term A) →
    AbortEquiv TEff.pure Γ₀ Δ (.let₁ (t.bsubst (FAssign.terms σ)) K) (normKK d σ k).term A := by
  have value : ∀ {m : Nat} {Δ : BoundCtx (Ty α) m} {X : Ty α} (K : Tm Empty Σ' (m + 1)),
      HasType Σ' Γ₀ (Δ.snoc X) K A →
      ∀ (k : {m' : Nat} → {Δ' : BoundCtx (Ty α) m'} → BoundCtx.Renaming Δ Δ' →
        Free Σ' false Δ' X → KT Δ' A),
      (∀ {m' : Nat} {Δ' : BoundCtx (Ty α) m'} (ρ : BoundCtx.Renaming Δ Δ') (v : Free Σ' false Δ' X),
        AbortEquiv TEff.pure Γ₀ Δ' (K.bsubst (contF ρ v)) (k ρ v).term A) →
      ∀ (t : Tm Empty Σ' m) (v : Free Σ' false Δ X), Equiv TEff.pure Γ₀ Δ t v.term X →
        AbortEquiv TEff.pure Γ₀ Δ (.let₁ t K) (k (.id Δ) v).term A := by
    intro m Δ X K hK k hk t v ht
    have e := Equiv.letBeta (pureEff := TEff.pure) (free_pureT v) (free_typed v) hK
    exact (Refinement.equiv ((Equiv.let₁ ht (.refl hK)).trans e)).trans (hk (.id Δ) v)
  intro n Γ t X d
  induction d with
  | @fv n β x C h => exact x.elim
  | @abort n Γ a C da ih =>
    intro m Δ σ K hK k hk
    have ha' := da.toHasType.bsubst (fterms_typed σ)
    -- `abort a` is `let x = a in abort x` (empty sequencing), and the
    -- continuation of an empty-typed computation receives no value
    have hab : HasType Σ' Γ₀ (Δ.snoc .empty) (.abort (.bv 0)) C := .abort .bv
    have e0 : AbortEquiv TEff.pure Γ₀ Δ (.abort (a.bsubst (FAssign.terms σ)))
        (.let₁ (a.bsubst (FAssign.terms σ)) (.abort (.bv 0))) C :=
      Refinement.primitive (LocallyNameless.AbortSequence.sequence ha') (.abort ha')
        (.let₁ ha' hab)
    have e1 := Equiv.bindLet (pureEff := TEff.pure) ha' hab hK
    exact ((Refinement.let₁ e0 (Refinement.refl hK)).trans (Refinement.equiv e1)).trans
      (ih σ _ (.let₁ hab hK.underBinder) _ (fun _ v => nomatch v))
  | bv => intro m Δ σ K hK k hk; exact value K hK k hk _ (σ _) (.refl (free_typed (σ _)))
  | unit => intro m Δ σ K hK k hk; exact value K hK k hk _ .unit (.refl .unit)
  | @pair n Γ a b A₁ B₁ da db iha ihb =>
    intro m Δ σ K hK k hk
    have hθ : ∀ j, HasType Σ' Γ₀ Δ (FAssign.terms σ j) (Γ.get j) := fterms_typed σ
    have ha' := da.toHasType.bsubst hθ
    have hb' := db.toHasType.bsubst hθ
    have hP : HasType Σ' Γ₀ ((Δ.snoc A₁).snoc B₁) (.pair (.bv 1) (.bv 0)) (.product A₁ B₁) :=
      .pair .bv .bv
    -- `(a, b)` is `let x = a in let y = b in (x, y)`, by pair eta and pair beta
    have ep := (Equiv.pairEta (pureEff := TEff.pure) (.pair ha' hb')).symm.trans
      (Equiv.pairBeta (pureEff := TEff.pure) ha' hb' hP)
    have e1 := Equiv.bindLet (pureEff := TEff.pure) ha' (.let₁ hb'.lift hP) hK
    have e2 := Equiv.bindLet (pureEff := TEff.pure) hb'.lift hP hK.underBinder
    have hK₁ : HasType Σ' Γ₀ (Δ.snoc A₁) (.let₁ (Tm.lift (b.bsubst (FAssign.terms σ)))
        (.let₁ (.pair (.bv 1) (.bv 0)) K.underBinder.underBinder)) A :=
      .let₁ hb'.lift (.let₁ hP hK.underBinder.underBinder)
    refine (Refinement.equiv (((Equiv.let₁ ep (.refl hK)).trans e1).trans
      (Equiv.let₁ (.refl ha') e2))).trans (iha σ _ hK₁ _
        (fun ρ x => ?_))
    change AbortEquiv TEff.pure Γ₀ _ (Tm.let₁
      ((Tm.lift (b.bsubst (FAssign.terms σ))).bsubst (contF ρ x))
      ((Tm.let₁ (.pair (.bv 1) (.bv 0)) K.underBinder.underBinder).bsubst
        (Tm.upSub (contF ρ x)))) _ A
    rw [lift_contF]
    have hK₂ := (HasType.let₁ hP hK.underBinder.underBinder).bsubst
      (upSub_typed (contF_typed ρ x) B₁)
    refine ihb (FAssign.rename σ ρ) _ hK₂ _ (fun ρ' y => ?_)
    rw [upSub_contF_contF]
    change AbortEquiv TEff.pure Γ₀ _ (Tm.let₁ (Tm.pair (x.rename ρ').term y.term)
      ((K.underBinder.underBinder).bsubst
        (Tm.upSub (contF₂ (ρ.comp ρ') (x.rename ρ') y)))) _ A
    rw [underUnder_contF₂ (X := .product A₁ B₁)]
    exact value_stepK K hK k hk (ρ.comp ρ') _ (.pair (x.rename ρ') y)
      (.refl (free_typed (.pair (x.rename ρ') y)))
  | @inl n Γ a A₁ B₁ da ih =>
    intro m Δ σ K hK k hk
    have ha' := da.toHasType.bsubst (fterms_typed σ)
    -- `inl a` is `let x = a in inl x`, by case eta and case beta
    have hl : HasType Σ' Γ₀ (Δ.snoc A₁) (.inl (.bv 0)) (.coprod A₁ B₁) := .inl .bv
    have hr : HasType Σ' Γ₀ (Δ.snoc B₁) (.inr (.bv 0)) (.coprod A₁ B₁) := .inr .bv
    have ei := (Equiv.caseBetaL (pureEff := TEff.pure) ha' hl hr).symm.trans
      (Equiv.caseEta (pureEff := TEff.pure) (.inl (B := B₁) ha'))
    have e1 := Equiv.bindLet (pureEff := TEff.pure) ha' hl hK
    refine (Refinement.equiv ((Equiv.let₁ ei.symm (.refl hK)).trans e1)).trans
      (ih σ _ (.let₁ (.inl .bv) hK.underBinder) _ (fun ρ x => ?_))
    change AbortEquiv TEff.pure Γ₀ _ (Tm.let₁ (Tm.inl x.term)
      ((K.underBinder).bsubst (Tm.upSub (contF ρ x)))) _ A
    rw [underBinder_contF (Y := .coprod A₁ B₁)]
    exact value_stepK K hK k hk ρ _ (.inl x) (.refl (free_typed (.inl (B := B₁) x)))
  | @inr n Γ b A₁ B₁ db ih =>
    intro m Δ σ K hK k hk
    have hb' := db.toHasType.bsubst (fterms_typed σ)
    have hl : HasType Σ' Γ₀ (Δ.snoc A₁) (.inl (.bv 0)) (.coprod A₁ B₁) := .inl .bv
    have hr : HasType Σ' Γ₀ (Δ.snoc B₁) (.inr (.bv 0)) (.coprod A₁ B₁) := .inr .bv
    have ei := (Equiv.caseBetaR (pureEff := TEff.pure) hb' hl hr).symm.trans
      (Equiv.caseEta (pureEff := TEff.pure) (.inr (A := A₁) hb'))
    have e1 := Equiv.bindLet (pureEff := TEff.pure) hb' hr hK
    refine (Refinement.equiv ((Equiv.let₁ ei.symm (.refl hK)).trans e1)).trans
      (ih σ _ (.let₁ (.inr .bv) hK.underBinder) _ (fun ρ y => ?_))
    change AbortEquiv TEff.pure Γ₀ _ (Tm.let₁ (Tm.inr y.term)
      ((K.underBinder).bsubst (Tm.upSub (contF ρ y)))) _ A
    rw [underBinder_contF (Y := .coprod A₁ B₁)]
    exact value_stepK K hK k hk ρ _ (.inr y) (.refl (free_typed (.inr (A := A₁) y)))
  | @op n Γ f v dv ih =>
    intro m Δ σ K hK k hk
    have hv' := dv.toHasType.bsubst (fterms_typed σ)
    -- `let x = f(v) in K` is `let y = v in let x = f(y) in K`
    have e1 := Equiv.bindOp (pureEff := TEff.pure) (f := f) hv' hK
    have step : ∀ (k' : {m' : Nat} → {Δ' : BoundCtx (Ty α) m'} → BoundCtx.Renaming Δ Δ' →
        Free Σ' false Δ' (instrSrc (τ := Ty α) f) → KT Δ' A),
        (∀ {m' : Nat} {Δ' : BoundCtx (Ty α) m'} (ρ : BoundCtx.Renaming Δ Δ')
          (x : Free Σ' false Δ' (instrSrc (τ := Ty α) f)),
          AbortEquiv TEff.pure Γ₀ Δ' (Tm.let₁ (Tm.op f x.term)
            (K.rename (ρ.up (instrTrg (τ := Ty α) f)).toFun)) (k' ρ x).term A) →
        AbortEquiv TEff.pure Γ₀ Δ (.let₁ ((Tm.op f v).bsubst (FAssign.terms σ)) K)
          (normKK dv σ k').term A := fun k' hk' => by
      refine (Refinement.equiv e1).trans
        (ih σ _ (.let₁ (.op .bv) hK.underBinder) k' (fun ρ x => ?_))
      change AbortEquiv TEff.pure Γ₀ _ (Tm.let₁ (Tm.op f x.term)
        ((K.underBinder).bsubst (Tm.upSub (contF ρ x)))) _ A
      rw [underBinder_contF (Y := instrTrg (τ := Ty α) f)]
      exact hk' ρ x
    rcases f with g | ⟨kk | u, p⟩
    · exact step _ (fun ρ x => value_stepK K hK k hk ρ _ (genValue g x) (genValue_equiv g x))
    · exact step _ (fun ρ x => req_stepK kk p K hK k hk ρ x)
    · cases u
      change Unit at p
      cases p
      exact step _ (fun ρ x => test_stepK K hK k hk ρ x)
  | @let₁ n Γ a b A₁ B₁ da db iha ihb =>
    intro m Δ σ K hK k hk
    have hθ : ∀ j, HasType Σ' Γ₀ Δ (FAssign.terms σ j) (Γ.get j) := fterms_typed σ
    have ha' := da.toHasType.bsubst hθ
    have hb' := db.toHasType.bsubst (upSub_typed hθ A₁)
    have e1 := Equiv.bindLet (pureEff := TEff.pure) ha' hb' hK
    refine (Refinement.equiv e1).trans (iha σ _ (.let₁ hb' hK.underBinder) _ (fun ρ v => ?_))
    change AbortEquiv TEff.pure Γ₀ _ (Tm.let₁ ((b.bsubst (Tm.upSub _)).bsubst (contF ρ v))
      ((K.underBinder).bsubst (Tm.upSub (contF ρ v)))) _ A
    rw [upSub_contF, underBinder_contF (Y := B₁)]
    exact ihb _ _ (hK.rename (ρ.up B₁)) _ (fun ρ' w => by
      rw [rename_comp_contF]
      exact hk _ w)
  | @let₂ n Γ e c A₁ B₁ C₁ de dc ihe ihc =>
    intro m Δ σ K hK k hk
    have hθ : ∀ j, HasType Σ' Γ₀ Δ (FAssign.terms σ j) (Γ.get j) := fterms_typed σ
    have he' := de.toHasType.bsubst hθ
    have hc' := dc.toHasType.bsubst (upSub_typed (upSub_typed hθ A₁) B₁)
    have hM : HasType Σ' Γ₀ ((Δ.snoc A₁).snoc B₁)
        (.let₁ (c.bsubst (Tm.upSub (Tm.upSub (FAssign.terms σ)))) K.underBinder.underBinder) A :=
      .let₁ hc' hK.underBinder.underBinder
    have e1 := Equiv.bindLetPair (pureEff := TEff.pure) he' hc' hK
    have e2 := Equiv.bindPair (pureEff := TEff.pure) he' hM
    refine (Refinement.equiv (e1.trans e2)).trans
      (ihe σ _ (.let₂ .bv hM.underTwoBinders) _ (fun ρ v => ?_))
    generalize v = w
    cases w with
    | pair x y =>
      refine (pair_openF ρ x y hM).trans ?_
      change AbortEquiv TEff.pure Γ₀ _ (Tm.let₁
        ((c.bsubst (Tm.upSub (Tm.upSub _))).bsubst (contF₂ ρ x y))
        ((K.underBinder.underBinder).bsubst (Tm.upSub (contF₂ ρ x y)))) _ A
      rw [upSub₂_contF₂, underUnder_contF₂ (X := C₁)]
      exact ihc _ _ (hK.rename (ρ.up C₁)) _ (fun ρ' w => by
        rw [rename_comp_contF]
        exact hk _ w)
  | @case n Γ e l r A₁ B₁ C₁ de dl dr ihe ihl ihr =>
    intro m Δ σ K hK k hk
    have hθ : ∀ j, HasType Σ' Γ₀ Δ (FAssign.terms σ j) (Γ.get j) := fterms_typed σ
    have he' := de.toHasType.bsubst hθ
    have hl' := dl.toHasType.bsubst (upSub_typed hθ A₁)
    have hr' := dr.toHasType.bsubst (upSub_typed hθ B₁)
    have hL : HasType Σ' Γ₀ (Δ.snoc A₁) (.let₁ (l.bsubst (Tm.upSub (FAssign.terms σ)))
        K.underBinder) A := .let₁ hl' hK.underBinder
    have hR : HasType Σ' Γ₀ (Δ.snoc B₁) (.let₁ (r.bsubst (Tm.upSub (FAssign.terms σ)))
        K.underBinder) A := .let₁ hr' hK.underBinder
    have e1 := Equiv.bindLetCase (pureEff := TEff.pure) he' hl' hr' hK
    have e2 := Equiv.bindCase (pureEff := TEff.pure) he' hL hR
    refine (Refinement.equiv (e1.trans e2)).trans
      (ihe σ _ (.case .bv hL.underBinder hR.underBinder) _ (fun ρ v => ?_))
    generalize v = w
    cases w with
    | inl x =>
      refine (inl_openF ρ x hL hR).trans ?_
      change AbortEquiv TEff.pure Γ₀ _ (Tm.let₁ ((l.bsubst (Tm.upSub _)).bsubst (contF ρ x))
        ((K.underBinder).bsubst (Tm.upSub (contF ρ x)))) _ A
      rw [upSub_contF, underBinder_contF (Y := C₁)]
      exact ihl _ _ (hK.rename (ρ.up C₁)) _ (fun ρ' w => by
        rw [rename_comp_contF]
        exact hk _ w)
    | inr y =>
      refine (inr_openF ρ y hL hR).trans ?_
      change AbortEquiv TEff.pure Γ₀ _ (Tm.let₁ ((r.bsubst (Tm.upSub _)).bsubst (contF ρ y))
        ((K.underBinder).bsubst (Tm.upSub (contF ρ y)))) _ A
      rw [upSub_contF, underBinder_contF (Y := C₁)]
      exact ihr _ _ (hK.rename (ρ.up C₁)) _ (fun ρ' w => by
        rw [rename_comp_contF]
        exact hk _ w)

/-- The leaves of `normKK` are the continuation's. -/
theorem normKK_tleaves {A : Ty α} : ∀ {n : Nat} {Γ : BoundCtx (Ty α) n} {t : Tm Empty Σ' n}
    {X : Ty α} (d : Derivation Σ' Γ₀ Γ t X) {m : Nat}
    {Δ : BoundCtx (Ty α) m} (σ : FAssign Σ' Γ Δ)
    (k : {m' : Nat} → {Δ' : BoundCtx (Ty α) m'} → BoundCtx.Renaming Δ Δ' → Free Σ' false Δ' X →
      KT Δ' A),
    (∀ {m' : Nat} {Δ' : BoundCtx (Ty α) m'} (ρ : BoundCtx.Renaming Δ Δ') (v : Free Σ' false Δ' X),
      (k ρ v).TLeaves) → (normKK d σ k).TLeaves := by
  intro n Γ t X d
  induction d with
  | @fv n β x C h => exact x.elim
  | abort da ih => intro m Δ σ k hk; exact ih σ _ (fun _ v => nomatch v)
  | bv => intro m Δ σ k hk; exact hk _ _
  | unit => intro m Δ σ k hk; exact hk _ _
  | pair da db iha ihb =>
    intro m Δ σ k hk
    exact iha σ _ (fun ρ x => ihb _ _ (fun ρ' y => hk _ _))
  | inl da ih => intro m Δ σ k hk; exact ih σ _ (fun ρ x => hk _ _)
  | inr db ih => intro m Δ σ k hk; exact ih σ _ (fun ρ y => hk _ _)
  | @op n Γ f v dv ih =>
    intro m Δ σ k hk
    rcases f with g | ⟨kk | u, p⟩
    · exact ih σ _ (fun ρ x => hk _ _)
    · exact ih σ _ (fun ρ x => fun s => hk _ _)
    · cases u
      change Unit at p
      cases p
      exact ih σ _ (fun ρ x => ⟨hk _ _, hk _ _⟩)
  | let₁ da db iha ihb =>
    intro m Δ σ k hk
    exact iha σ _ (fun ρ v => ihb _ _ (fun ρ' w => hk _ _))
  | let₂ de dc ihe ihc =>
    intro m Δ σ k hk
    refine ihe σ _ (fun ρ v => ?_)
    generalize v = w
    cases w with
    | pair x y => exact ihc _ _ (fun ρ' w => hk _ _)
  | case de dl dr ihe ihl ihr =>
    intro m Δ σ k hk
    refine ihe σ _ (fun ρ v => ?_)
    generalize v = w
    cases w with
    | inl x => exact ihl _ _ (fun ρ' w => hk _ _)
    | inr y => exact ihr _ _ (fun ρ' w => hk _ _)

/-! ## Derivable correctness of the normalizer -/

/-- **The normalizer is derivably correct**, for every derivation and
assignment. -/
theorem knorm_equiv {n : Nat} {Γ : BoundCtx (Ty α) n} {t : Tm Empty Σ' n} {A : Ty α}
    (d : Derivation Σ' Γ₀ Γ t A) {m : Nat} {Δ : BoundCtx (Ty α) m} (σ : FAssign Σ' Γ Δ) :
    AbortEquiv TEff.pure Γ₀ Δ (t.bsubst (FAssign.terms σ)) (KTree.knorm d σ).term A := by
  have ht := d.toHasType.bsubst (fterms_typed σ)
  exact (Refinement.equiv (Equiv.letEta (pureEff := TEff.pure) ht).symm).trans
    (normKK_equiv d σ (.bv 0) .bv _ (fun ρ v => Refinement.refl (free_typed v)))

/-- **Every leaf of the normal form is test-free**: leaves are symbolic
values. -/
theorem knorm_tleaves {n : Nat} {Γ : BoundCtx (Ty α) n} {t : Tm Empty Σ' n} {A : Ty α}
    (d : Derivation Σ' Γ₀ Γ t A) {m : Nat} {Δ : BoundCtx (Ty α) m} (σ : FAssign Σ' Γ Δ) :
    (KTree.knorm d σ).TLeaves :=
  normKK_tleaves d σ _ (fun _ v => free_tfree v)

/-! ## The identity assignment -/

theorem ofAtomic_term {n : Nat} {Γ : BoundCtx (Ty α) n} (hΓ : Atomic Γ) (i : Fin n) :
    ((FAssign.ofAtomic hΓ : FAssign Σ' Γ Γ) i).term = .bv i := by
  rw [FAssign.ofAtomic, MixedProofs.ofSymbol_term]
  exact atomAssign_term hΓ i

theorem fterms_id {n : Nat} {Γ : BoundCtx (Ty α) n} (hΓ : Atomic Γ) (t : Tm Empty Σ' n) :
    t.bsubst (FAssign.terms (FAssign.ofAtomic hΓ : FAssign Σ' Γ Γ)) = t :=
  (Tm.bsubst_congr (ofAtomic_term hΓ) t).trans (Tm.bsubst_id t)

/-- At an atomic context, the keyed normal form of a term is a tree
with test-free leaves, derivably equal to the term. -/
theorem knorm_spec {n : Nat} {Γ : BoundCtx (Ty α) n} {t : Tm Empty Σ' n} {A : Ty α}
    (hΓ : Atomic Γ) (d : Derivation Σ' Γ₀ Γ t A) :
    (KTree.knorm d (FAssign.ofAtomic hΓ)).TLeaves ∧
      AbortEquiv TEff.pure Γ₀ Γ t (KTree.knorm d (FAssign.ofAtomic hΓ)).term A := by
  have e := knorm_equiv d (FAssign.ofAtomic hΓ)
  rw [fterms_id hΓ] at e
  exact ⟨knorm_tleaves d _, e⟩

variable [∀ k, Preorder (P k)]

local notation "Qd" => Ordered.caseTheory (tTheory (G := G) (gsrc := gsrc) (gtrg := gtrg)
  (K := K) (P := P) (src := src) (trg := trg) (a₀ := a₀))

/-- **Terms are compared through their keyed normal forms.** -/
theorem kterm_iff_norm {n : Nat} {Γ : BoundCtx (Ty α) n} {t u : Tm Empty Σ' n} {A : Ty α}
    (hΓ : Atomic Γ) (d : Derivation Σ' Γ₀ Γ t A) (e : Derivation Σ' Γ₀ Γ u A) :
    Refinement TEff.pure Γ₀ Qd Γ t u A ↔
      Refinement TEff.pure Γ₀ Qd Γ (KTree.knorm d (FAssign.ofAtomic hΓ)).term
        (KTree.knorm e (FAssign.ofAtomic hΓ)).term A := by
  have et := knorm_equiv d (FAssign.ofAtomic hΓ)
  have eu := knorm_equiv e (FAssign.ofAtomic hΓ)
  rw [fterms_id hΓ] at et eu
  exact refine_iff_of_abortEquiv et eu

/-- **Readback of terms through their keyed normal forms**, with no supplied tree. -/
theorem kterm_refine {n : Nat} {Γ : BoundCtx (Ty α) n} {t u : Tm Empty Σ' n} {A : Ty α}
    (hΓ : Atomic Γ) (d : Derivation Σ' Γ₀ Γ t A) (e : Derivation Σ' Γ₀ Γ u A)
    (h : ∀ δ : Code Σ' → Bool, Tagged.outcomes (trun δ d (codeEnv hΓ)) ⊆
      Tagged.outcomes (trun δ e (codeEnv hΓ))) :
    Refinement TEff.pure Γ₀ Qd Γ t u A := by
  obtain ⟨hT, et⟩ := knorm_spec hΓ d
  obtain ⟨hU, eu⟩ := knorm_spec hΓ e
  refine (refine_iff_of_abortEquiv et eu).mpr (ktree_read hΓ _ _ hT hU (fun δ => ?_))
  rw [← trun_of_abortEquiv δ d _ et, ← trun_of_abortEquiv δ e _ eu]
  exact h δ

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestProofs
