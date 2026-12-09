module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.KTree.Ctx.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.KTreeNorm
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.BTreeCtx
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.BTreeRead

/-! # Proofs: keyed normal forms over composite input contexts

- **Readback and reassembly along a keyed plan** (`kplan_refine`): the `shape`
  and `exch` nodes of `CPlan` (runs pulled back by `trun_open_pull` and
  `trun_rename`, refinements reassembled by `refine_shape_ext_at` and the inverse
  exchange), with the keyed readback `kterm_refine` at the atomic leaves.
- **Plan synthesis** (`kplan_synth`): every context has a keyed plan for every
  pair of terms, by induction on the number of non-atom slots: move a
  composite slot to the newest position and open it at each shape.
- **Canonical context leaves**: running a substitution is running the term at
  the substituted values (`trun_substDer`); every valuation of a context is the
  value of the leaf assignment of some leaf at some valuation of its atoms
  (`cshape_decomp`); so the runs of the keyed normal form at a leaf are the runs
  of the term at the leaf's values (`trun_knorm_leaf`).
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
local notation "KP" => KPlan G gsrc gtrg K P src trg a₀

/-! ## Readback and reassembly along a keyed plan -/

variable [∀ k, Preorder (P k)]

local notation "Qd" => Ordered.caseTheory (tTheory (G := G) (gsrc := gsrc) (gtrg := gtrg)
  (K := K) (P := P) (src := src) (trg := trg) (a₀ := a₀))

/-- **Along a keyed plan, runs included at every valuation give refinement.** -/
theorem kplan_refine {A : Ty α} : ∀ {n : Nat} {Γ : BoundCtx (Ty α) n} {t u : Tm Empty Σ' n},
    KP A Γ t u → ∀ (d : Derivation Σ' Γ₀ Γ t A) (e : Derivation Σ' Γ₀ Γ u A),
    (∀ (δ : Code Σ' → Bool) (ρ : BoundEnv (CVal α Σ') Γ),
      Tagged.outcomes (trun δ d ρ) ⊆ Tagged.outcomes (trun δ e ρ)) →
    Refinement TEff.pure Γ₀ Qd Γ t u A := by
  intro n Γ t u W
  induction W with
  | leaf hΓ => exact fun d e h => kterm_refine hΓ d e (fun δ => h δ _)
  | @shape n Γ X t u next ih =>
    intro d e h
    refine PreProdProofs.refine_shape_ext_at seq_test test_renameStable X d.toHasType
      e.toHasType (fun s => ?_)
    obtain ⟨dopen⟩ := Derivation.ofHasType (s.open_typed d.toHasType)
    obtain ⟨eopen⟩ := Derivation.ofHasType (s.open_typed e.toHasType)
    refine ih s dopen eopen (fun δ ρ => ?_)
    rw [trun_open_pull δ s d dopen, trun_open_pull δ s e eopen]
    exact h δ _
  | @exch n Γ t u k next ih =>
    intro d e h
    have back := PreProdProofs.refine_rename_at test_renameStable
      (ih (d.rename (exchange Γ k)) (e.rename (exchange Γ k)) (fun δ ρ => by
        rw [trun_rename δ d (exchange Γ k) (PreProdProofs.cpullEnv (exchange Γ k) ρ) ρ
            (fun _ => (cast_heq _ _).symm),
          trun_rename δ e (exchange Γ k) (PreProdProofs.cpullEnv (exchange Γ k) ρ) ρ
            (fun _ => (cast_heq _ _).symm)]
        exact h δ _)) (exchangeInv Γ k)
    change Refinement _ _ _ _ ((t.rename (exchange Γ k).toFun).rename (exchangeInv Γ k).toFun)
      ((u.rename (exchange Γ k).toFun).rename (exchangeInv Γ k).toFun) _ at back
    rwa [rename_exchange_back, rename_exchange_back] at back

/-! ## Plan synthesis -/

/-- `0` at an atom type, `1` elsewhere. -/
def slotW : Ty α → Nat
  | .base _ => 0
  | _ => 1

/-- The number of non-atom slots. -/
def nonAtoms : {n : Nat} → BoundCtx (Ty α) n → Nat
  | _, .nil => 0
  | _, .snoc Γ X => nonAtoms Γ + slotW X

omit [∀ k, Preorder (P k)] in
theorem nonAtoms_extend {R : Ty α} (s : Shape R) :
    ∀ {n : Nat} (Δ : BoundCtx (Ty α) n), nonAtoms (s.extend Δ).2 = nonAtoms Δ := by
  induction s with
  | atom a => intro n Δ; rfl
  | unit => intro n Δ; rfl
  | pair s₁ s₂ ih₁ ih₂ => intro n Δ; exact (ih₁ _).trans (ih₂ Δ)
  | inl s ih => exact ih
  | inr s ih => exact ih

omit [∀ k, Preorder (P k)] in
theorem nonAtoms_remove : ∀ {n : Nat} (Γ : BoundCtx (Ty α) (n + 1)) (k : Fin (n + 1)),
    nonAtoms Γ = nonAtoms (removeSlot Γ k) + slotW (Γ.get k)
  | 0, .snoc β A, k => by
    have : k = 0 := Fin.fin_one_eq_zero k
    subst this; rfl
  | m + 1, .snoc β A, k => by
    cases k using Fin.cases with
    | zero => rfl
    | succ j =>
      change nonAtoms β + slotW A = (nonAtoms (removeSlot β j) + slotW A) + slotW (β.get j)
      rw [nonAtoms_remove β j]
      omega

omit [∀ k, Preorder (P k)] in
theorem atomic_of_nonAtoms : ∀ {n : Nat} (Γ : BoundCtx (Ty α) n), nonAtoms Γ = 0 → Atomic Γ
  | _, .nil, _ => fun i => i.elim0
  | _, .snoc Γ X, h => by
    change nonAtoms Γ + slotW X = 0 at h
    have hΓ := atomic_of_nonAtoms Γ (by omega)
    intro i
    cases i using Fin.cases with
    | zero =>
      cases X with
      | base a => exact ⟨a, rfl⟩
      | _ => simp [slotW] at h
    | succ j => exact hΓ j

omit [∀ k, Preorder (P k)] in
theorem exists_nonAtom : ∀ {n : Nat} (Γ : BoundCtx (Ty α) n), nonAtoms Γ ≠ 0 →
    ∃ k : Fin n, slotW (Γ.get k) = 1
  | _, .nil, h => (h rfl).elim
  | _, .snoc Γ X, h => by
    change nonAtoms Γ + slotW X ≠ 0 at h
    by_cases hX : slotW X = 0
    · obtain ⟨k, hk⟩ := exists_nonAtom Γ (by omega)
      exact ⟨k.succ, hk⟩
    · refine ⟨0, ?_⟩
      change slotW X = 1
      cases X <;> simp_all [slotW]

omit [∀ k, Preorder (P k)] in
/-- **Every context has a keyed plan** for every pair of terms. -/
theorem kplan_synth {A : Ty α} : ∀ (N : Nat) {n : Nat} {Γ : BoundCtx (Ty α) n}
    {t u : Tm Empty Σ' n}, nonAtoms Γ ≤ N → KP A Γ t u := by
  intro N
  induction N with
  | zero => intro n Γ t u hN; exact .leaf (atomic_of_nonAtoms Γ (by omega))
  | succ N ih =>
    intro n Γ t u hN
    by_cases h0 : nonAtoms Γ = 0
    · exact .leaf (atomic_of_nonAtoms Γ h0)
    obtain ⟨k, hk⟩ := exists_nonAtom Γ h0
    cases n with
    | zero => exact k.elim0
    | succ n =>
      refine .exch k (.shape fun s => ih ?_)
      rw [nonAtoms_extend]
      have := nonAtoms_remove Γ k
      omega

/-- **Runs included at every valuation give refinement**, for any two terms
over **any** input context. -/
theorem kctx_refine {n : Nat} {Γ : BoundCtx (Ty α) n} {t u : Tm Empty Σ' n} {A : Ty α}
    (d : Derivation Σ' Γ₀ Γ t A) (e : Derivation Σ' Γ₀ Γ u A)
    (h : ∀ (δ : Code Σ' → Bool) (ρ : BoundEnv (CVal α Σ') Γ),
      Tagged.outcomes (trun δ d ρ) ⊆ Tagged.outcomes (trun δ e ρ)) :
    Refinement TEff.pure Γ₀ Qd Γ t u A :=
  kplan_refine (kplan_synth _ le_rfl) d e h

/-! ## Running substitutions -/

/-- **Running a substitution is running the term at the substituted values.** -/
theorem trun_substDer (δ : Code Σ' → Bool) {n : Nat} {Γ : BoundCtx (Ty α) n}
    {t : Tm Empty Σ' n} {A : Ty α} (d : Derivation Σ' Γ₀ Γ t A) :
    ∀ {m : Nat} {Δ : BoundCtx (Ty α) m} (θ : Fin n → Tm Empty Σ' m)
    (dθ : (i : Fin n) → Derivation Σ' Γ₀ Δ (θ i) (Γ.get i)) (srcE : BoundEnv (CVal α Σ') Γ)
    (tgt : BoundEnv (CVal α Σ') Δ), (∀ i, trun δ (dθ i) tgt = pure (srcE i)) →
    trun δ (substDer d θ dθ) tgt = trun δ d srcE := by
  induction d with
  | fv | unit => intros; rfl
  | bv => intro m Δ θ dθ srcE tgt hθ; exact hθ _
  | op _ ih | inl _ ih | inr _ ih | abort _ ih =>
    intro m Δ θ dθ srcE tgt hθ
    simp only [trun] at ih ⊢
    simp only [substDer, LocallyNameless.Derivation.denote, ih θ dθ srcE tgt hθ]
  | pair _ _ left right =>
    intro m Δ θ dθ srcE tgt hθ
    simp only [trun] at left right ⊢
    simp only [substDer, LocallyNameless.Derivation.denote, left θ dθ srcE tgt hθ,
      right θ dθ srcE tgt hθ]
  | let₁ _ _ producer body =>
    intro m Δ θ dθ srcE tgt hθ
    have hp := producer θ dθ srcE tgt hθ
    simp only [trun] at hp body ⊢
    simp only [substDer, LocallyNameless.Derivation.denote, hp]
    apply bind_congr
    intro value
    refine body _ _ _ _ (fun i => ?_)
    cases i using Fin.cases with
    | zero => rfl
    | succ j => exact (trun_rename δ (dθ j) _ tgt _ (fun _ => HEq.rfl)).trans (hθ j)
  | let₂ _ _ producer body =>
    intro m Δ θ dθ srcE tgt hθ
    have hp := producer θ dθ srcE tgt hθ
    simp only [trun] at hp body ⊢
    simp only [substDer, LocallyNameless.Derivation.denote, hp]
    apply bind_congr
    intro value
    refine body _ _ _ _ (fun i => ?_)
    cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      cases j using Fin.cases with
      | zero => rfl
      | succ q =>
        exact ((trun_rename δ _ _ _ _ (fun _ => HEq.rfl)).trans
          (trun_rename δ (dθ q) _ tgt _ (fun _ => HEq.rfl))).trans (hθ q)
  | case _ _ _ scrutinee left right =>
    intro m Δ θ dθ srcE tgt hθ
    have hs := scrutinee θ dθ srcE tgt hθ
    simp only [trun] at hs left right ⊢
    simp only [substDer, LocallyNameless.Derivation.denote, hs]
    apply bind_congr
    intro value
    cases Isotope.Semantics.CoproductModel.coprodEquiv (D := CVal α Σ') _ _ value with
    | inl a =>
      refine left _ _ _ _ (fun i => ?_)
      cases i using Fin.cases with
      | zero => rfl
      | succ j => exact (trun_rename δ (dθ j) _ tgt _ (fun _ => HEq.rfl)).trans (hθ j)
    | inr b =>
      refine right _ _ _ _ (fun i => ?_)
      cases i using Fin.cases with
      | zero => rfl
      | succ j => exact (trun_rename δ (dθ j) _ tgt _ (fun _ => HEq.rfl)).trans (hθ j)

/-- **The keyed normal form under an assignment runs the term at the
assignment's values.** -/
theorem trun_knorm (δ : Code Σ' → Bool) {n m : Nat} {Γ : BoundCtx (Ty α) n}
    {Δ : BoundCtx (Ty α) m} {t : Tm Empty Σ' n} {A : Ty α} (d : Derivation Σ' Γ₀ Γ t A)
    (σ : FAssign Σ' Γ Δ) (ρ : BoundEnv (CVal α Σ') Δ) :
    trun δ (KTree.knorm d σ).termDer ρ = trun δ d (fun i => (σ i).eval ρ) := by
  rw [← trun_of_abortEquiv δ (substDer d (FAssign.terms σ) (fun i => (σ i).derivation)) _
    (knorm_equiv d σ) ρ]
  exact trun_substDer δ d _ _ _ ρ (fun i => trun_free δ (σ i) ρ)

/-! ## Canonical context leaves -/

omit [∀ k, Preorder (P k)] in
theorem cshape_atomic : ∀ {n : Nat} {Γ : BoundCtx (Ty α) n} (c : CShape Γ),
    Atomic (CShape.flat c).2
  | _, .nil, _ => fun i => i.elim0
  | _, .snoc _ _, c => atomic_extend c.2 (cshape_atomic c.1)

omit [∀ k, Preorder (P k)] in
theorem free_eval_agree {n m : Nat} {Γ : BoundCtx (Ty α) n} {Γ' : BoundCtx (Ty α) m}
    (w : BoundCtx.Renaming Γ Γ') {A : Ty α} (e : Free Σ' false Γ A) (ρ : BoundEnv (CVal α Σ') Γ)
    (ρ' : BoundEnv (CVal α Σ') Γ') (agree : ∀ i, HEq (ρ' (w.toFun i)) (ρ i)) :
    (e.rename w).eval ρ' = e.eval ρ := by
  rw [free_eval_rename]
  congr 1
  funext i
  exact eq_of_heq ((cast_heq _ _).trans (agree i))

omit [∀ k, Preorder (P k)] in
/-- **Every value is the value of a shape** at a valuation of its fresh atoms
that keeps the older slots. -/
theorem shape_decomp : ∀ (X : Ty α) (v : CVal α Σ' X) {m : Nat} (Δ : BoundCtx (Ty α) m)
    (ρ : BoundEnv (CVal α Σ') Δ), ∃ (s : Shape X) (ρ' : BoundEnv (CVal α Σ') (s.extend Δ).2),
      (∀ i, HEq (ρ' ((s.weaken Δ).toFun i)) (ρ i)) ∧
        (Free.ofSymbol (Φ := Σ') (pe := false) (s.symbol Δ)).eval ρ' = v
  | .base a, v, _, _, ρ => ⟨.atom a, ρ.snoc v, fun _ => HEq.rfl, rfl⟩
  | .unit, v, _, _, ρ => ⟨.unit, ρ, fun _ => HEq.rfl, rfl⟩
  | .empty, v, _, _, _ => nomatch v
  | .product A B, (v₁, v₂), _, Δ, ρ => by
    obtain ⟨s₂, ρ₂, a₂, e₂⟩ := shape_decomp B v₂ Δ ρ
    obtain ⟨s₁, ρ₁, a₁, e₁⟩ := shape_decomp A v₁ _ ρ₂
    refine ⟨.pair s₁ s₂, ρ₁, fun i => (a₁ _).trans (a₂ i), ?_⟩
    change ((Free.ofSymbol (s₁.symbol _)).eval ρ₁,
      (Free.ofSymbol ((s₂.symbol Δ).rename (s₁.weaken _))).eval ρ₁) = (v₁, v₂)
    rw [e₁, eval_ofSymbol_rename, ← e₂]
    congr 2
    funext i
    exact eq_of_heq ((cast_heq _ _).trans (a₁ i))
  | .coprod A B, .inl v, _, Δ, ρ => by
    obtain ⟨s, ρ', a, e⟩ := shape_decomp A v Δ ρ
    exact ⟨.inl s, ρ', a, congrArg Sum.inl e⟩
  | .coprod A B, .inr v, _, Δ, ρ => by
    obtain ⟨s, ρ', a, e⟩ := shape_decomp B v Δ ρ
    exact ⟨.inr s, ρ', a, congrArg Sum.inr e⟩

omit [∀ k, Preorder (P k)] in
/-- **Every valuation of a context is the value of a canonical leaf's
assignment** at some valuation of the leaf's atoms. -/
theorem cshape_decomp : ∀ {n : Nat} {Γ : BoundCtx (Ty α) n} (ρ : BoundEnv (CVal α Σ') Γ),
    ∃ (c : CShape Γ) (ρ' : BoundEnv (CVal α Σ') (CShape.flat c).2),
      (fun i => ((CShape.assign c : FAssign Σ' Γ _) i).eval ρ') = ρ
  | _, .nil, _ => ⟨(), fun i => i.elim0, funext fun i => i.elim0⟩
  | _, .snoc Γ X, ρ => by
    obtain ⟨c, ρc, hc⟩ := cshape_decomp (Γ := Γ) (fun i => ρ i.succ)
    obtain ⟨s, ρ', agree, hs⟩ := shape_decomp X (ρ 0) _ ρc
    refine ⟨(c, s), ρ', funext fun i => ?_⟩
    cases i using Fin.cases with
    | zero => exact hs
    | succ j =>
      change ((CShape.assign c j).rename (s.weaken _)).eval ρ' = ρ j.succ
      rw [free_eval_agree _ _ ρc ρ' agree]
      exact congrFun hc j

/-- **Composite input contexts, through the keyed normal forms at the canonical
leaves.** -/
theorem kctx_iff_leaves {n : Nat} {Γ : BoundCtx (Ty α) n} {t u : Tm Empty Σ' n} {A : Ty α}
    (d : Derivation Σ' Γ₀ Γ t A) (e : Derivation Σ' Γ₀ Γ u A) :
    Refinement TEff.pure Γ₀ Qd Γ t u A ↔
      ∀ c : CShape Γ, Refinement TEff.pure Γ₀ Qd (CShape.flat c).2
        (KTree.knorm d (CShape.assign c)).term (KTree.knorm e (CShape.assign c)).term A := by
  constructor
  · intro h c
    refine ktree_read (cshape_atomic c) _ _ (knorm_tleaves d _) (knorm_tleaves e _)
      (fun δ => ?_)
    rw [trun_knorm, trun_knorm]
    exact trun_le_of_refinement δ d e h _
  · intro h
    refine kctx_refine d e (fun δ ρ => ?_)
    obtain ⟨c, ρ', hc⟩ := cshape_decomp ρ
    have hs := trun_le_of_refinement δ (KTree.knorm d _).termDer (KTree.knorm e _).termDer (h c) ρ'
    rw [trun_knorm, trun_knorm, hc] at hs
    exact hs

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestProofs
