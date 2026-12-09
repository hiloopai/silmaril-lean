module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.BTree.Ctx.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.BTreeOpen
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.Exchange

/-! # Proofs: composite input contexts by shape opening

Three implications around an opening plan `W : CPlan Γ t u A`:

- `runs_of_refine` (soundness): refinement includes the runs of every test
  model at **every** valuation of `Γ`, whatever the codes of its atoms;
- `leaves_of_runs` (readback): inclusion of the runs at every valuation gives
  refinement of the two witnesses at every leaf. A `shape` node pulls the runs
  of the openings back to the runs of `t`, `u` at the shape's value
  (`trun_open_pull`), an `exch` node through the exchange renaming
  (`trun_rename`), and a leaf compares its witnesses by `btree_refine` at the
  canonical input codes, the only place where distinct codes are used;
- `refine_of_leaves` (reassembly): refinements of the witnesses give
  refinement of `t`, `u`: derivable equality at a leaf, shape extensionality
  (`PreProdProofs.refine_shape_ext_at`) at a `shape` node, and the inverse
  exchange renaming at an `exch` node.

`open_equiv`: opening a slot at a shape preserves derivable equality, and
`built_open`: a built term opens to the tree of the shape (`open_built`).
`slotPlan` is the plan of one composite slot over an atomic context.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestProofs

open LocallyNameless (AbortEquiv Derivation Equiv HasType Refinement Tm)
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
local notation "CP" => CPlan G gsrc gtrg K P src trg a₀

/-! ## Opening preserves derivable equality -/

theorem open_inst {n : Nat} {Γ : BoundCtx (Ty α) n} {X : Ty α} (s : Shape X)
    (b : Tm Empty Σ' (n + 1)) :
    Tm.instantiate (b.rename ((s.weaken Γ).up X).toFun) (s.symbol Γ).term = s.open Γ b := by
  rw [Tm.instantiate, Tm.bsubst_rename]
  exact Tm.bsubst_congr (Fin.cases rfl (fun _ => rfl)) b

/-- **Opening a slot at a shape preserves derivable equality.** -/
theorem open_equiv {n : Nat} {Γ : BoundCtx (Ty α) n} {X A : Ty α} (s : Shape X)
    {t u : Tm Empty Σ' (n + 1)} (h : Equiv TEff.pure Γ₀ (Γ.snoc X) t u A) :
    Equiv TEff.pure Γ₀ (s.extend Γ).2 (s.open Γ t) (s.open Γ u) A := by
  obtain ⟨ht, hu⟩ := h.hasType
  have et := Equiv.letBeta (pureEff := TEff.pure) (symbol_pureT (s.symbol Γ))
    (symbol_typed (Φ := Σ') (s.symbol Γ)) (ht.rename ((s.weaken Γ).up X))
  have eu := Equiv.letBeta (pureEff := TEff.pure) (symbol_pureT (s.symbol Γ))
    (symbol_typed (Φ := Σ') (s.symbol Γ)) (hu.rename ((s.weaken Γ).up X))
  rw [open_inst] at et eu
  exact et.symm.trans ((Equiv.let₁
    (LocallyNameless.Equiv.refl (symbol_typed (Φ := Σ') (s.symbol Γ)))
    (h.rename ((s.weaken Γ).up X))).trans eu)

/-- **A built term opens to the tree of the shape.** -/
theorem built_open {n : Nat} {Γ : BoundCtx (Ty α) n} {X A : Ty α}
    (C : (s : Shape X) → BT (s.extend Γ).2 A) (s : Shape X) :
    Equiv TEff.pure Γ₀ (s.extend Γ).2 (s.open Γ (BTree.built C)) (C s).term A :=
  open_built (fun s => (C s).term) (fun s => (C s).termDer.toHasType) s

/-- The plan of one composite slot `X` over an atomic context, with one witness
per shape on each side. -/
def slotPlan {n : Nat} {Γ : BoundCtx (Ty α) n} {X A : Ty α} (hΓ : Atomic Γ)
    {t u : Tm Empty Σ' (n + 1)} (T U : (s : Shape X) → BT (s.extend Γ).2 A)
    (hT : ∀ s, (T s).TLeaves) (hU : ∀ s, (U s).TLeaves)
    (ht : ∀ s, AbortEquiv TEff.pure Γ₀ (s.extend Γ).2 (s.open Γ t) (T s).term A)
    (hu : ∀ s, AbortEquiv TEff.pure Γ₀ (s.extend Γ).2 (s.open Γ u) (U s).term A) : CP A (Γ.snoc X) t u :=
  .shape fun s => .leaf (atomic_extend s hΓ) (T s) (U s) (hT s) (hU s) (ht s) (hu s)

theorem slotPlan_leaves {n : Nat} {Γ : BoundCtx (Ty α) n} {X A : Ty α} (hΓ : Atomic Γ)
    {t u : Tm Empty Σ' (n + 1)} (T U : (s : Shape X) → BT (s.extend Γ).2 A)
    (hT : ∀ s, (T s).TLeaves) (hU : ∀ s, (U s).TLeaves)
    (ht : ∀ s, AbortEquiv TEff.pure Γ₀ (s.extend Γ).2 (s.open Γ t) (T s).term A)
    (hu : ∀ s, AbortEquiv TEff.pure Γ₀ (s.extend Γ).2 (s.open Γ u) (U s).term A)
    (R : {m : Nat} → {Δ : BoundCtx (Ty α) m} → BT Δ A → BT Δ A → Prop) :
    (slotPlan hΓ T U hT hU ht hu).Leaves R ↔ ∀ s, R (T s) (U s) :=
  Iff.rfl

variable [∀ k, Preorder (P k)]

local notation "Qd" => Ordered.caseTheory (tTheory (G := G) (gsrc := gsrc) (gtrg := gtrg)
  (K := K) (P := P) (src := src) (trg := trg) (a₀ := a₀))

/-! ## Soundness, readback and reassembly -/

/-- **Soundness at every valuation.** -/
theorem runs_of_refine {n : Nat} {Γ : BoundCtx (Ty α) n} {t u : Tm Empty Σ' n} {A : Ty α}
    (d : Derivation Σ' Γ₀ Γ t A) (e : Derivation Σ' Γ₀ Γ u A)
    (h : Refinement TEff.pure Γ₀ Qd Γ t u A) (δ : Code Σ' → Bool) (ρ : BoundEnv (CVal α Σ') Γ) :
    Tagged.outcomes (trun δ d ρ) ⊆ Tagged.outcomes (trun δ e ρ) :=
  trun_le_of_valid δ d e (Ordered.valid_of_refinement TEff.pure h d e) ρ

/-- **Readback**: runs included at every valuation give refinement of the
witnesses at every leaf. -/
theorem leaves_of_runs {A : Ty α} : ∀ {n : Nat} {Γ : BoundCtx (Ty α) n} {t u : Tm Empty Σ' n}
    (W : CP A Γ t u) (d : Derivation Σ' Γ₀ Γ t A) (e : Derivation Σ' Γ₀ Γ u A),
    (∀ (δ : Code Σ' → Bool) (ρ : BoundEnv (CVal α Σ') Γ),
      Tagged.outcomes (trun δ d ρ) ⊆ Tagged.outcomes (trun δ e ρ)) →
    W.Leaves (fun {_} {Δ} T U => Refinement TEff.pure Γ₀ Qd Δ T.term U.term A) := by
  intro n Γ t u W
  induction W with
  | leaf hΓ T U hT hU ht hu =>
    intro d e h
    refine btree_refine hΓ T U hT hU (fun δ => ?_)
    rw [trun_of_abortEquiv δ T.termDer d (AbortEquiv.symm ht),
      trun_of_abortEquiv δ U.termDer e (AbortEquiv.symm hu)]
    exact h δ _
  | @shape n Γ X t u next ih =>
    intro d e h s
    obtain ⟨dopen⟩ := Derivation.ofHasType (s.open_typed d.toHasType)
    obtain ⟨eopen⟩ := Derivation.ofHasType (s.open_typed e.toHasType)
    refine ih s dopen eopen (fun δ ρ => ?_)
    rw [trun_open_pull δ s d dopen, trun_open_pull δ s e eopen]
    exact h δ _
  | @exch n Γ t u k next ih =>
    intro d e h
    refine ih (d.rename (exchange Γ k)) (e.rename (exchange Γ k)) (fun δ ρ => ?_)
    rw [trun_rename δ d (exchange Γ k) (PreProdProofs.cpullEnv (exchange Γ k) ρ) ρ
        (fun _ => (cast_heq _ _).symm),
      trun_rename δ e (exchange Γ k) (PreProdProofs.cpullEnv (exchange Γ k) ρ) ρ
        (fun _ => (cast_heq _ _).symm)]
    exact h δ _

omit [∀ k, Preorder (P k)] in
theorem rename_exchange_back {n : Nat} (Γ : BoundCtx (Ty α) (n + 1)) (k : Fin (n + 1))
    (t : Tm Empty Σ' (n + 1)) :
    (t.rename (exchange Γ k).toFun).rename (exchangeInv Γ k).toFun = t := by
  rw [Tm.rename_comp]
  exact (Tm.rename_congr (fun i => exchange_back_to Γ k i) t).trans (Tm.rename_id t)

/-- **Reassembly**: refinements of the witnesses at every leaf give
refinement of the original terms. -/
theorem refine_of_leaves {A : Ty α} : ∀ {n : Nat} {Γ : BoundCtx (Ty α) n} {t u : Tm Empty Σ' n}
    (W : CP A Γ t u), HasType Σ' Γ₀ Γ t A → HasType Σ' Γ₀ Γ u A →
    W.Leaves (fun {_} {Δ} T U => Refinement TEff.pure Γ₀ Qd Δ T.term U.term A) →
    Refinement TEff.pure Γ₀ Qd Γ t u A := by
  intro n Γ t u W
  induction W with
  | leaf hΓ T U hT hU ht hu =>
    intro _ _ h
    exact (PreProdProofs.refine_of_abortEquiv_at seq_test ht).trans
      (h.trans (PreProdProofs.refine_of_abortEquiv_at seq_test (AbortEquiv.symm hu)))
  | @shape n Γ X t u next ih =>
    intro dt du h
    exact PreProdProofs.refine_shape_ext_at seq_test test_renameStable X dt du
      (fun s => ih s (s.open_typed dt) (s.open_typed du) (h s))
  | @exch n Γ t u k next ih =>
    intro dt du h
    have back := PreProdProofs.refine_rename_at test_renameStable
      (ih (dt.rename (exchange Γ k)) (du.rename (exchange Γ k)) h) (exchangeInv Γ k)
    change Refinement _ _ _ _ ((t.rename (exchange Γ k).toFun).rename (exchangeInv Γ k).toFun)
      ((u.rename (exchange Γ k).toFun).rename (exchangeInv Γ k).toFun) _ at back
    rwa [rename_exchange_back, rename_exchange_back] at back

/-! ## The iffs -/

theorem ctx_iff_runs {n : Nat} {Γ : BoundCtx (Ty α) n} {t u : Tm Empty Σ' n} {A : Ty α}
    (W : CP A Γ t u) (d : Derivation Σ' Γ₀ Γ t A) (e : Derivation Σ' Γ₀ Γ u A) :
    Refinement TEff.pure Γ₀ Qd Γ t u A ↔
      ∀ (δ : Code Σ' → Bool) (ρ : BoundEnv (CVal α Σ') Γ),
        Tagged.outcomes (trun δ d ρ) ⊆ Tagged.outcomes (trun δ e ρ) :=
  ⟨runs_of_refine d e, fun h => refine_of_leaves W d.toHasType e.toHasType
    (leaves_of_runs W d e h)⟩

theorem ctx_iff_valid {n : Nat} {Γ : BoundCtx (Ty α) n} {t u : Tm Empty Σ' n} {A : Ty α}
    (W : CP A Γ t u) (d : Derivation Σ' Γ₀ Γ t A) (e : Derivation Σ' Γ₀ Γ u A) :
    Refinement TEff.pure Γ₀ Qd Γ t u A ↔
      OrderedLocallySmallValidity TEff.pure
        (Ordered.embedTheory (tTheory (G := G) (gsrc := gsrc) (gtrg := gtrg) (K := K) (P := P)
          (src := src) (trg := trg) (a₀ := a₀)))
        (Morphism.CaseIter.derivation d) (Morphism.CaseIter.derivation e) :=
  ⟨fun h => Ordered.valid_of_refinement TEff.pure h d e,
    fun hv => (ctx_iff_runs W d e).mpr fun δ ρ => trun_le_of_valid δ d e hv ρ⟩

theorem ctx_iff_leaves {n : Nat} {Γ : BoundCtx (Ty α) n} {t u : Tm Empty Σ' n} {A : Ty α}
    (W : CP A Γ t u) (d : Derivation Σ' Γ₀ Γ t A) (e : Derivation Σ' Γ₀ Γ u A) :
    Refinement TEff.pure Γ₀ Qd Γ t u A ↔
      W.Leaves (fun {_} {Δ} T U => Refinement TEff.pure Γ₀ Qd Δ T.term U.term A) :=
  ⟨fun h => leaves_of_runs W d e (runs_of_refine d e h),
    refine_of_leaves W d.toHasType e.toHasType⟩

omit [∀ k, Preorder (P k)] in
theorem leaves_mono {A : Ty α}
    {R R' : {m : Nat} → {Δ : BoundCtx (Ty α) m} → BT Δ A → BT Δ A → Prop}
    (hR : ∀ {m : Nat} {Δ : BoundCtx (Ty α) m} (T U : BT Δ A), R T U → R' T U) :
    ∀ {n : Nat} {Γ : BoundCtx (Ty α) n} {t u : Tm Empty Σ' n} (W : CP A Γ t u),
      W.Leaves R → W.Leaves R' := by
  intro n Γ t u W
  induction W with
  | leaf _ T U => exact hR T U
  | shape next ih => exact fun h s => ih s (h s)
  | exch k next ih => exact ih

/-- The witnesses compared by validity (`btree_iff_valid`). -/
theorem leaves_valid_iff {A : Ty α} : ∀ {n : Nat} {Γ : BoundCtx (Ty α) n}
    {t u : Tm Empty Σ' n} (W : CP A Γ t u),
    W.Leaves (fun {_} {Δ} T U => Refinement TEff.pure Γ₀ Qd Δ T.term U.term A) ↔
      W.Leaves (fun T U => OrderedLocallySmallValidity TEff.pure
        (Ordered.embedTheory (tTheory (G := G) (gsrc := gsrc) (gtrg := gtrg) (K := K) (P := P)
          (src := src) (trg := trg) (a₀ := a₀)))
        (Morphism.CaseIter.derivation T.termDer) (Morphism.CaseIter.derivation U.termDer)) := by
  intro n Γ t u W
  induction W with
  | leaf hΓ T U hT hU =>
    exact ⟨fun h => Ordered.valid_of_refinement TEff.pure h _ _,
      fun hv => btree_refine hΓ T U hT hU (fun δ => trun_le_of_valid δ _ _ hv _)⟩
  | shape next ih => exact forall_congr' fun s => ih s
  | exch k next ih => exact ih

theorem slot_iff {n : Nat} {Γ : BoundCtx (Ty α) n} {X A : Ty α} (hΓ : Atomic Γ)
    {t u : Tm Empty Σ' (n + 1)} (d : Derivation Σ' Γ₀ (Γ.snoc X) t A)
    (e : Derivation Σ' Γ₀ (Γ.snoc X) u A) (T U : (s : Shape X) → BT (s.extend Γ).2 A)
    (hT : ∀ s, (T s).TLeaves) (hU : ∀ s, (U s).TLeaves)
    (ht : ∀ s, AbortEquiv TEff.pure Γ₀ (s.extend Γ).2 (s.open Γ t) (T s).term A)
    (hu : ∀ s, AbortEquiv TEff.pure Γ₀ (s.extend Γ).2 (s.open Γ u) (U s).term A) :
    Refinement TEff.pure Γ₀ Qd (Γ.snoc X) t u A ↔
      ∀ s, Refinement TEff.pure Γ₀ Qd (s.extend Γ).2 (T s).term (U s).term A :=
  ctx_iff_leaves (slotPlan hΓ T U hT hU ht hu) d e

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestProofs
