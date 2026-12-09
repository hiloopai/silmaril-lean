module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.Shape.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.Opaque
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreProd.Shape
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreProd.Run
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.Shape

/-! # Proofs: reply reflection through the finite shape decomposition

The per-shape request interface, for any reply type built from atoms, unit,
products and sums:

- `trun_open_pull` / `trun_open`: a shape's opening of a continuation runs the
  continuation at the shape's value (typed reindexing, `Shape.open`);
- `request_cancel_reply`: run inclusion of two requests with the same key and
  operand gives run inclusion of the continuations at **every** reply value,
  including replies whose payload codes alias inputs, earlier replies, or each
  other (soundness side);
- `request_cancel_shape`: in particular at each shape's canonical reply over
  its fresh atom slots (`MixedProofs.Shape.cfreshEnv`), as runs of the shape
  openings (readback side);
- `request_reassemble`: per-shape refinements of the openings reassemble under
  **one** request, by shape extensionality (`refine_shape_ext_at`) and `let`
  congruence with the label order.

`gread_TO`, `gread_OT` and `gtree_read` use the interface for `GTree`s:
generic requests against aligned generic requests, and against opaque
test-free leaves whose request heads bind the reply whole. Below the generic
requests, the `skel` subtrees (with tests, including tests of reply atoms) are
read by `tree_read_opaque`, `readTO` and `readOT` at the fresh environments.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestProofs

open LocallyNameless (AbortEquiv Derivation Equiv HasType Pure Refinement Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open PreProd (PrSig PTy)
open PreProdProofs (mem_oeval oeval_error)
open MixedProofs (CSeparated CBounded mem_pending mem_pure)
open PreTest

set_option backward.isDefEq.respectTransparency false

variable {α : Type} {K : Type} {G : Type} {gsrc : G → Ty α} {gtrg : G → PTy α} {P : K → Type}
  {src trg : K → Ty α} {a₀ : α} [∀ k, Preorder (P k)]

local notation "Σ'" => TSig G gsrc gtrg K P src trg a₀
local notation "GT" => GTree G gsrc gtrg K P src trg a₀
local notation "SK" => Skel G gsrc gtrg K P src trg a₀
local notation "Qd" => Ordered.caseTheory (tTheory (G := G) (gsrc := gsrc) (gtrg := gtrg)
  (K := K) (P := P) (src := src) (trg := trg) (a₀ := a₀))

omit [∀ k, Preorder (P k)] in
private theorem of_mul_ne_one₅ (e : CEvent α Σ') (w : FreeMonoid (CEvent α Σ')) :
    FreeMonoid.of e * w ≠ 1 := by
  intro h
  have := congrArg FreeMonoid.toList h
  simp at this

/-! ## Shapes in the test-model runs -/

omit [∀ k, Preorder (P k)] in
theorem symbol_pureT {n : Nat} {Δ : BoundCtx (Ty α) n} {A : Ty α} (v : Symbol Δ A) :
    Pure TEff.pure (v.term : Tm Empty Σ' n) := by
  induction v with
  | var => exact .bv
  | unit => exact .unit
  | pair _ _ iha ihb => exact .pair iha ihb
  | inl _ ih => exact .inl ih
  | inr _ ih => exact .inr ih

theorem trun_symbol (δ : Code Σ' → Bool) {n : Nat} {Δ : BoundCtx (Ty α) n} {A : Ty α}
    (a : Symbol Δ A) (ρ : BoundEnv (CVal α Σ') Δ) :
    trun δ (a.derivation (Φ := Σ')) ρ = pure ((Free.ofSymbol (Φ := Σ') (pe := false) a).eval ρ) := by
  induction a with
  | var i _ h => exact trun_var δ i h ρ
  | unit => rfl
  | pair a b ha hb =>
    change (trun δ a.derivation ρ >>= fun x => trun δ b.derivation ρ >>= fun y => pure (x, y)) = _
    rw [ha, hb, pure_bind, pure_bind]
    rfl
  | inl a ih =>
    change (trun δ a.derivation ρ >>= fun x => pure (Sum.inl x)) = _
    rw [ih, pure_bind]
    rfl
  | inr a ih =>
    change (trun δ a.derivation ρ >>= fun x => pure (Sum.inr x)) = _
    rw [ih, pure_bind]
    rfl

/-- **Typed reindexing in the runs**: a shape's opening of a continuation runs
the continuation at the shape's value, at any environment. -/
theorem trun_open_pull (δ : Code Σ' → Bool) {n : Nat} {Δ : BoundCtx (Ty α) n} {R D : Ty α}
    (s : Shape R) {body : Tm Empty Σ' (n + 1)} (dk : Derivation Σ' Γ₀ (Δ.snoc R) body D)
    (dopen : Derivation Σ' Γ₀ (s.extend Δ).2 (s.open Δ body) D)
    (ρ : BoundEnv (CVal α Σ') (s.extend Δ).2) :
    trun δ dopen ρ = trun δ dk (PreProdProofs.cpullEnv ((s.weaken Δ).up R)
      (ρ.snoc ((Free.ofSymbol (Φ := Σ') (pe := false) (s.symbol Δ)).eval ρ))) := by
  have inst : Tm.instantiate (body.rename ((s.weaken Δ).up R).toFun) (s.symbol Δ).term =
      s.open Δ body := by
    rw [Tm.instantiate, Tm.bsubst_rename]
    exact Tm.bsubst_congr (Fin.cases rfl (fun _ => rfl)) body
  have beta := Equiv.letBeta (pureEff := TEff.pure) (symbol_pureT (s.symbol Δ))
    (symbol_typed (s.symbol Δ)) (dk.toHasType.rename ((s.weaken Δ).up R))
  rw [inst] at beta
  rw [trun_of_abortEquiv δ dopen (.let₁ (s.symbol Δ).derivation (dk.rename ((s.weaken Δ).up R)))
    (.equiv beta.symm) ρ]
  change (trun δ (s.symbol Δ).derivation ρ >>= fun y =>
    trun δ (dk.rename ((s.weaken Δ).up R)) (ρ.snoc y)) = _
  rw [trun_symbol, pure_bind]
  exact trun_rename δ dk _ _ _ (fun _ => (cast_heq _ _).symm)

/-- **Typed reindexing in the runs**, at any environment of the shape's
extension agreeing with `ρ` on the older slots. -/
theorem trun_open_agree (δ : Code Σ' → Bool) {n : Nat} {Δ : BoundCtx (Ty α) n} {R D : Ty α}
    (s : Shape R) {body : Tm Empty Σ' (n + 1)} (dk : Derivation Σ' Γ₀ (Δ.snoc R) body D)
    (dopen : Derivation Σ' Γ₀ (s.extend Δ).2 (s.open Δ body) D)
    (ρ' : BoundEnv (CVal α Σ') (s.extend Δ).2) (ρ : BoundEnv (CVal α Σ') Δ)
    (agree : ∀ i, HEq (ρ' ((s.weaken Δ).toFun i)) (ρ i)) :
    trun δ dopen ρ' =
      trun δ dk (ρ.snoc ((Free.ofSymbol (Φ := Σ') (pe := false) (s.symbol Δ)).eval ρ')) := by
  rw [trun_open_pull δ s dk dopen]
  congr 1
  funext i
  refine eq_of_heq ((cast_heq _ _).trans ?_)
  cases i using Fin.cases with
  | zero => exact HEq.rfl
  | succ j => exact agree j

/-- The canonical reply of a shape over its fresh atom slots `N`, `N + 1`, …. -/
abbrev shapeReply {R : Ty α} (s : Shape R) {n : Nat} {Γ : BoundCtx (Ty α) n}
    (ρ : BoundEnv (CVal α Σ') Γ) (N : Nat) : CVal α Σ' R :=
  (Free.ofSymbol (Φ := Σ') (pe := false) (s.symbol Γ)).eval (MixedProofs.Shape.cfreshEnv s ρ N)

/-- At a shape's fresh environment, its opening runs the continuation at the
shape's canonical reply. -/
theorem trun_open (δ : Code Σ' → Bool) {n : Nat} {Δ : BoundCtx (Ty α) n} {R D : Ty α}
    (s : Shape R) {body : Tm Empty Σ' (n + 1)} (dk : Derivation Σ' Γ₀ (Δ.snoc R) body D)
    (dopen : Derivation Σ' Γ₀ (s.extend Δ).2 (s.open Δ body) D)
    (ρ : BoundEnv (CVal α Σ') Δ) (N : Nat) :
    trun δ dopen (MixedProofs.Shape.cfreshEnv s ρ N) = trun δ dk (ρ.snoc (shapeReply s ρ N)) := by
  rw [trun_open_pull δ s dk dopen]
  congr 1
  funext i
  refine eq_of_heq ((cast_heq _ _).trans ?_)
  cases i using Fin.cases with
  | zero => exact HEq.rfl
  | succ j => exact MixedProofs.Shape.cfreshEnv_agree s ρ N j

/-- A shape's opening of an opaque continuation is an opaque leaf. -/
theorem indiff_open {n : Nat} {Δ : BoundCtx (Ty α) n} {R D : Ty α} (s : Shape R)
    {body : Tm Empty Σ' (n + 1)} (dk : Derivation Σ' Γ₀ (Δ.snoc R) body D)
    (dopen : Derivation Σ' Γ₀ (s.extend Δ).2 (s.open Δ body) D) (hd : Indiff dk) :
    Indiff dopen := fun δ ρ => by
  rw [trun_open_pull δ s dk dopen ρ, hd δ, ← PreProdProofs.ocrun_open_pull s dk dopen ρ]

omit [∀ k, Preorder (P k)] in
theorem atomic_extend {R : Ty α} (s : Shape R) :
    ∀ {n : Nat} {Γ : BoundCtx (Ty α) n}, Atomic Γ → Atomic (s.extend Γ).2 := by
  induction s with
  | atom a => exact fun hΓ i => Fin.cases ⟨a, rfl⟩ (fun j => hΓ j) i
  | unit => exact fun hΓ => hΓ
  | pair s₁ s₂ ih₁ ih₂ => exact fun hΓ => ih₁ (ih₂ hΓ)
  | inl _ ih => exact ih
  | inr _ ih => exact ih

/-! ## The per-shape request interface -/

/-- **Exchange cancellation at every reply.** Two requests with the same key and
operand whose runs are included have included continuations at every reply
value, whatever its payload codes. -/
theorem request_cancel_reply (δ : Code Σ' → Bool) (k : K) (p q : P k) {n : Nat}
    {Γ : BoundCtx (Ty α) n} (v : Free Σ' false Γ (src k)) {b b' : Tm Empty Σ' (n + 1)} {A : Ty α}
    (db : Derivation Σ' Γ₀ (Γ.snoc (trg k)) b A) (db' : Derivation Σ' Γ₀ (Γ.snoc (trg k)) b' A)
    (ρ : BoundEnv (CVal α Σ') Γ)
    (h : Tagged.outcomes (trun δ (.let₁ (.op (f := (TSig.eprim k p : Σ')) v.derivation) db) ρ) ⊆
      Tagged.outcomes (trun δ (.let₁ (.op (f := (TSig.eprim k q : Σ')) v.derivation) db') ρ))
    (y : CVal α Σ' (trg k)) :
    Tagged.outcomes (trun δ db (ρ.snoc y)) ⊆ Tagged.outcomes (trun δ db' (ρ.snoc y)) := by
  rw [trun_requestF, trun_requestF] at h
  exact bind_cancelG k p q (v.eval ρ) _ _ h y

/-- **Per-shape exchange cancellation**: at each shape's fresh atom slots, the
two shape openings have included runs. -/
theorem request_cancel_shape (δ : Code Σ' → Bool) (k : K) (p q : P k) {n : Nat}
    {Γ : BoundCtx (Ty α) n} (v : Free Σ' false Γ (src k)) {b b' : Tm Empty Σ' (n + 1)} {A : Ty α}
    (db : Derivation Σ' Γ₀ (Γ.snoc (trg k)) b A) (db' : Derivation Σ' Γ₀ (Γ.snoc (trg k)) b' A)
    (ρ : BoundEnv (CVal α Σ') Γ)
    (h : Tagged.outcomes (trun δ (.let₁ (.op (f := (TSig.eprim k p : Σ')) v.derivation) db) ρ) ⊆
      Tagged.outcomes (trun δ (.let₁ (.op (f := (TSig.eprim k q : Σ')) v.derivation) db') ρ))
    (s : Shape (trg k)) (N : Nat) (dob : Derivation Σ' Γ₀ (s.extend Γ).2 (s.open Γ b) A)
    (dob' : Derivation Σ' Γ₀ (s.extend Γ).2 (s.open Γ b') A) :
    Tagged.outcomes (trun δ dob (MixedProofs.Shape.cfreshEnv s ρ N)) ⊆
      Tagged.outcomes (trun δ dob' (MixedProofs.Shape.cfreshEnv s ρ N)) := by
  rw [trun_open δ s db dob ρ N, trun_open δ s db' dob' ρ N]
  exact request_cancel_reply δ k p q v db db' ρ h _

/-- **Reassembly under one request**: per-shape refinements of the openings,
and the label order, give refinement of the two requests. -/
theorem request_reassemble (k : K) {p q : P k} (hpq : p ≤ q) {n : Nat} {Γ : BoundCtx (Ty α) n}
    (v : Free Σ' false Γ (src k)) {b b' : Tm Empty Σ' (n + 1)} {A : Ty α}
    (db : HasType Σ' Γ₀ (Γ.snoc (trg k)) b A) (db' : HasType Σ' Γ₀ (Γ.snoc (trg k)) b' A)
    (h : ∀ s : Shape (trg k),
      Refinement TEff.pure Γ₀ Qd (s.extend Γ).2 (s.open Γ b) (s.open Γ b') A) :
    Refinement TEff.pure Γ₀ Qd Γ (.let₁ (.op (TSig.eprim k p : Σ') v.term) b)
      (.let₁ (.op (TSig.eprim k q : Σ') v.term) b') A := by
  have hB := PreProdProofs.refine_shape_ext_at seq_test test_renameStable (trg k) db db' h
  have hv : HasType Σ' Γ₀ Γ v.term (src k) := v.derivation.toHasType
  have hp := HasType.op (Φ := Σ') (Γ := Γ₀) (f := (TSig.eprim k p : Σ')) hv
  have hq := HasType.op (Φ := Σ') (Γ := Γ₀) (f := (TSig.eprim k q : Σ')) hv
  exact (Refinement.let₁ (Refinement.refl hp) hB).trans
    (Refinement.let₁ (.primitive (Or.inl ⟨k, p, q, v.term, hpq, rfl, rfl⟩) hp hq)
      (Refinement.refl db'))

/-! ## Fresh shape environments, transparently -/

omit [∀ k, Preorder (P k)] in
/-- The fresh atom slots of a shape keep the transparent separation and bound. -/
theorem fresh_shape {R : Ty α} (s : Shape R) : ∀ {n : Nat} {Γ : BoundCtx (Ty α) n}
    {ρ : BoundEnv (CVal α Σ') Γ} {N : Nat}, TSep ρ → TBnd ρ N →
    TSep (MixedProofs.Shape.cfreshEnv s ρ N) ∧
      TBnd (MixedProofs.Shape.cfreshEnv s ρ N) (N + MixedProofs.shapeSize s) := by
  induction s with
  | atom a => exact fun tsep tbnd => ⟨tsep_snoc tsep tbnd (rfl : Ty.base a = .base a),
      tbnd_snoc tbnd (rfl : Ty.base a = .base a)⟩
  | unit => exact fun tsep tbnd => ⟨tsep, tbnd⟩
  | pair s₁ s₂ ih₁ ih₂ =>
    intro n Γ ρ N tsep tbnd
    obtain ⟨t2, b2⟩ := ih₂ tsep tbnd
    obtain ⟨t1, b1⟩ := ih₁ t2 b2
    refine ⟨t1, ?_⟩
    have e : N + MixedProofs.shapeSize s₂ + MixedProofs.shapeSize s₁ =
        N + MixedProofs.shapeSize (Shape.pair s₁ s₂) := by
      simp only [MixedProofs.shapeSize]
      omega
    exact e ▸ b1
  | inl _ ih => exact ih
  | inr _ ih => exact ih

omit [∀ k, Preorder (P k)] in
theorem avoid_none {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} (S : SK Γ A)
    (ρ : BoundEnv (CVal α Σ') Γ) : S.TAvoid (Known ρ (fun _ => none)) :=
  avoid_mono S (fun i hk => by obtain ⟨_, hs⟩ := hk; simp at hs) (avoid_false S)

/-! ## Readback of request trees with per-shape continuations -/

/-- **A tree against an opaque leaf.** -/
theorem gread_TO : ∀ {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} (T : GT Γ A), T.Coherent →
    Atomic Γ → (ρ : BoundEnv (CVal α Σ') Γ) → CSeparated ρ → TSep ρ → (N : Nat) →
    CBounded ρ N → TBnd ρ N → {t : Tm Empty Σ' n} → (d : Derivation Σ' Γ₀ Γ t A) → Indiff d →
    (∀ δ, Tagged.outcomes (trun δ T.termDer ρ) ⊆ Tagged.outcomes (trun δ d ρ)) →
    Refinement TEff.pure Γ₀ Qd Γ T.term t A := by
  intro n Γ A T
  induction T with
  | skel S =>
    intro _ hΓ ρ sep tsep N bnd tbnd t d hd h
    exact readTO S.size S le_rfl hΓ ρ sep tsep N bnd tbnd (fun _ => none)
      (fun _ _ e => by cases e) (avoid_none S ρ) d hd (fun δ _ => h δ)
  | req k p v typed next ih =>
    intro hc hΓ ρ sep tsep N bnd tbnd t d hd h
    obtain ⟨u, ph, hu⟩ := leaf_head hΓ d
    have hdu := indiff_congr d ph.typing hu hd
    have runs : ∀ δ, Tagged.outcomes (trun δ d ρ) = Tagged.outcomes (trun δ ph.typing ρ) :=
      fun δ => by rw [trun_of_abortEquiv δ d ph.typing (abortEquiv_mono hu) ρ]
    have tagT : (Except.error ⟨(TSig.eprim k p : Σ'), v.eval ρ⟩,
        (1 : FreeMonoid (CEvent α Σ'))) ∈ Tagged.outcomes (PreProd.ocrun ph.typing ρ) := by
      rw [← hdu (fun _ => false) ρ, ← runs]
      apply h _
      change _ ∈ Tagged.outcomes
        (trun _ (.let₁ (.op (f := (TSig.eprim k p : Σ')) v.derivation) typed) ρ)
      rw [trun_requestF, Tagged.mem_bind]
      exact .inl ⟨_, rfl, mem_oeval.mpr ⟨p, le_rfl, mem_pending.mpr (.inl ⟨rfl, rfl⟩)⟩⟩
    cases ph with
    | ret w =>
      exfalso
      rw [PHead.typing, PreProdProofs.ocrun_free] at tagT
      cases (mem_pure.mp tagT).1
    | @request _ _ _ f hf arg body' typed' next' heads replay =>
      change _ ∈ Tagged.outcomes (PreProd.ocrun (.let₁ (.op arg.derivation) typed') ρ) at tagT
      rw [PreProdProofs.request_ocrun, Tagged.mem_bind] at tagT
      cases f with
      | gen g => exact absurd rfl hf
      | prim key qf =>
      rcases tagT with ⟨tc, htc, hmem⟩ | ⟨y, uu, vv, hy, _, huv⟩
      · obtain ⟨_, p'', hp'', hc'⟩ := oeval_error hmem
        obtain ⟨hf', harg⟩ := CCall.mk.inj ((Except.error.inj htc).trans hc')
        obtain ⟨hk, hpp⟩ := PrSig.prim.inj hf'
        subst hk
        obtain rfl := eq_of_heq hpp
        have hcode : arg.eval ρ = v.eval ρ := (eq_of_heq harg).symm
        have hav := MixedProofs.eval_injective_of (pe := false) (A := src k) sep bnd hcode
        subst hav
        have hd' : Indiff (.let₁ (.op (f := (TSig.eprim k qf : Σ')) arg.derivation) typed') :=
          indiff_congr d _ hu hd
        have hbody := indiff_bodyF k qf arg typed' hd'
        have incl : ∀ δ, Tagged.outcomes
            (trun δ (.let₁ (.op (f := (TSig.eprim k p : Σ')) arg.derivation) typed) ρ) ⊆
            Tagged.outcomes
              (trun δ (.let₁ (.op (f := (TSig.eprim k qf : Σ')) arg.derivation) typed') ρ) :=
          fun δ => by
            rw [← trun_of_abortEquiv δ d _ (abortEquiv_mono hu) ρ]
            exact h δ
        refine (request_reassemble k hp'' arg typed.toHasType typed'.toHasType
          (fun s => ?_)).trans (refine_of_false (AbortEquiv.symm hu))
        obtain ⟨dob⟩ := Derivation.ofHasType (s.open_typed typed.toHasType)
        obtain ⟨dob'⟩ := Derivation.ofHasType (s.open_typed typed'.toHasType)
        obtain ⟨sep', bnd'⟩ := MixedProofs.Shape.cfreshEnv_separated s sep bnd
        obtain ⟨tsep', tbnd'⟩ := fresh_shape s tsep tbnd
        have hcs := hc s
        have ihs := ih s hcs.2 (atomic_extend s hΓ) _ sep' tsep' _ bnd' tbnd' dob'
          (indiff_open s typed' dob' hbody) (fun δ => by
            rw [← trun_of_abortEquiv δ dob (next s).termDer (.equiv hcs.1) _]
            exact request_cancel_shape δ k p qf arg typed typed' ρ (incl δ) s N dob dob')
        exact (Refinement.equiv hcs.1).trans ihs
      · obtain ⟨e', rfl⟩ := PreProdProofs.oeval_ok hy
        exact absurd huv (of_mul_ne_one₅ e' vv)

/-- **An opaque leaf against a tree.** -/
theorem gread_OT : ∀ {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} (T : GT Γ A), T.Coherent →
    Atomic Γ → (ρ : BoundEnv (CVal α Σ') Γ) → CSeparated ρ → TSep ρ → (N : Nat) →
    CBounded ρ N → TBnd ρ N → {t : Tm Empty Σ' n} → (d : Derivation Σ' Γ₀ Γ t A) → Indiff d →
    (∀ δ, Tagged.outcomes (trun δ d ρ) ⊆ Tagged.outcomes (trun δ T.termDer ρ)) →
    Refinement TEff.pure Γ₀ Qd Γ t T.term A := by
  intro n Γ A T
  induction T with
  | skel S =>
    intro _ hΓ ρ sep tsep N bnd tbnd t d hd h
    exact readOT S.size S le_rfl hΓ ρ sep tsep N bnd tbnd (fun _ => none)
      (fun _ _ e => by cases e) (avoid_none S ρ) d hd (fun δ _ => h δ)
  | req k p v typed next ih =>
    intro hc hΓ ρ sep tsep N bnd tbnd t d hd h
    obtain ⟨u, ph, hu⟩ := leaf_head hΓ d
    have hdu := indiff_congr d ph.typing hu hd
    have hle : Tagged.outcomes (PreProd.ocrun ph.typing ρ) ⊆ Tagged.outcomes (trun (fun _ => false)
        (.let₁ (.op (f := (TSig.eprim k p : Σ')) v.derivation) typed) ρ) := by
      rw [← hdu (fun _ => false) ρ, ← trun_of_abortEquiv _ d ph.typing (abortEquiv_mono hu) ρ]
      exact h _
    rw [trun_requestF] at hle
    cases ph with
    | ret w =>
      exfalso
      have hm := hle (by rw [PHead.typing, PreProdProofs.ocrun_free]; exact mem_pure.mpr ⟨rfl, rfl⟩)
      exact ok_not_req hm
    | @request _ _ _ f hf arg body' typed' next' heads replay =>
      cases f with
      | gen g => exact absurd rfl hf
      | prim key qf =>
      have own : (Except.error ⟨(PrSig.prim key qf : Σ'), arg.eval ρ⟩,
          (1 : FreeMonoid (CEvent α Σ'))) ∈
          Tagged.outcomes (PreProd.ocrun (.let₁ (.op arg.derivation) typed') ρ) := by
        rw [PreProdProofs.request_ocrun, Tagged.mem_bind]
        exact .inl ⟨_, rfl, mem_oeval.mpr ⟨qf, le_rfl, mem_pending.mpr (.inl ⟨rfl, rfl⟩)⟩⟩
      rcases Tagged.mem_bind.mp (hle own) with ⟨tc, htc, hmem⟩ | ⟨y, uu, vv, hy, _, huv⟩
      · obtain ⟨_, p'', hp'', hc'⟩ := oeval_error hmem
        obtain ⟨hf', harg⟩ := CCall.mk.inj ((Except.error.inj htc).trans hc')
        obtain ⟨hk, hpp⟩ := PrSig.prim.inj hf'
        subst hk
        obtain rfl := eq_of_heq hpp
        have hcode : arg.eval ρ = v.eval ρ := eq_of_heq harg
        have hav := MixedProofs.eval_injective_of (pe := false) (A := src k) sep bnd hcode
        subst hav
        have hd' : Indiff (.let₁ (.op (f := (TSig.eprim k qf : Σ')) arg.derivation) typed') :=
          indiff_congr d _ hu hd
        have hbody := indiff_bodyF k qf arg typed' hd'
        have incl : ∀ δ, Tagged.outcomes
            (trun δ (.let₁ (.op (f := (TSig.eprim k qf : Σ')) arg.derivation) typed') ρ) ⊆
            Tagged.outcomes
              (trun δ (.let₁ (.op (f := (TSig.eprim k p : Σ')) arg.derivation) typed) ρ) :=
          fun δ => by
            rw [← trun_of_abortEquiv δ d _ (abortEquiv_mono hu) ρ]
            exact h δ
        refine (refine_of_false hu).trans (request_reassemble k hp'' arg typed'.toHasType
          typed.toHasType (fun s => ?_))
        obtain ⟨dob⟩ := Derivation.ofHasType (s.open_typed typed.toHasType)
        obtain ⟨dob'⟩ := Derivation.ofHasType (s.open_typed typed'.toHasType)
        obtain ⟨sep', bnd'⟩ := MixedProofs.Shape.cfreshEnv_separated s sep bnd
        obtain ⟨tsep', tbnd'⟩ := fresh_shape s tsep tbnd
        have hcs := hc s
        have ihs := ih s hcs.2 (atomic_extend s hΓ) _ sep' tsep' _ bnd' tbnd' dob'
          (indiff_open s typed' dob' hbody) (fun δ => by
            rw [← trun_of_abortEquiv δ dob (next s).termDer (.equiv hcs.1) _]
            exact request_cancel_shape δ k qf p arg typed' typed ρ (incl δ) s N dob' dob)
        exact ihs.trans (Refinement.equiv hcs.1.symm)
      · obtain ⟨e', rfl⟩ := PreProdProofs.oeval_ok hy
        exact absurd huv (of_mul_ne_one₅ e' vv)

/-- **Readback of aligned request trees with per-shape continuations.** -/
theorem gtree_read {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} {T U : GT Γ A}
    (hal : GTree.Aligned T U) : T.Coherent → U.Coherent → Atomic Γ →
    (ρ : BoundEnv (CVal α Σ') Γ) → CSeparated ρ → TSep ρ → (N : Nat) → CBounded ρ N →
    TBnd ρ N →
    (∀ δ, Tagged.outcomes (trun δ T.termDer ρ) ⊆ Tagged.outcomes (trun δ U.termDer ρ)) →
    Refinement TEff.pure Γ₀ Qd Γ T.term U.term A := by
  induction hal with
  | skel S S' =>
    intro _ _ hΓ ρ sep tsep N bnd tbnd h
    exact tree_read_opaque (S.size + S'.size) S S' le_rfl hΓ ρ sep tsep N bnd tbnd
      (fun _ => none) (fun _ _ e => by cases e) (avoid_none S ρ) (avoid_none S' ρ)
      (fun δ _ => h δ)
  | req k p p' v v' db db' next next' _ ih =>
    intro hcT hcU hΓ ρ sep tsep N bnd tbnd h
    have hm := h (fun _ => false) (by
      change _ ∈ Tagged.outcomes
        (trun _ (.let₁ (.op (f := (TSig.eprim k p : Σ')) v.derivation) db) ρ)
      rw [trun_requestF, Tagged.mem_bind]
      exact .inl ⟨_, rfl, mem_oeval.mpr ⟨p, le_rfl, mem_pending.mpr (.inl ⟨rfl, rfl⟩)⟩⟩)
    change _ ∈ Tagged.outcomes
      (trun _ (.let₁ (.op (f := (TSig.eprim k p' : Σ')) v'.derivation) db') ρ) at hm
    rw [trun_requestF] at hm
    obtain ⟨hpp, hcode⟩ := tag_same hm
    have hvv := MixedProofs.eval_injective_of (pe := false) sep bnd hcode
    subst hvv
    refine request_reassemble k hpp v db.toHasType db'.toHasType (fun s => ?_)
    obtain ⟨dob⟩ := Derivation.ofHasType (s.open_typed db.toHasType)
    obtain ⟨dob'⟩ := Derivation.ofHasType (s.open_typed db'.toHasType)
    obtain ⟨sep', bnd'⟩ := MixedProofs.Shape.cfreshEnv_separated s sep bnd
    obtain ⟨tsep', tbnd'⟩ := fresh_shape s tsep tbnd
    have hcs := hcT s
    have hcs' := hcU s
    have ihs := ih s hcs.2 hcs'.2 (atomic_extend s hΓ) _ sep' tsep' _ bnd' tbnd' (fun δ => by
      rw [← trun_of_abortEquiv δ dob (next s).termDer (.equiv hcs.1) _,
        ← trun_of_abortEquiv δ dob' (next' s).termDer (.equiv hcs'.1) _]
      exact request_cancel_shape δ k p p' v db db' ρ (h δ) s N dob dob')
    exact (Refinement.equiv hcs.1).trans (ihs.trans (Refinement.equiv hcs'.1.symm))

/-- **Readback of aligned request trees** at the canonical input codes. -/
theorem gtree_refine {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} (hΓ : Atomic Γ) {T U : GT Γ A}
    (hal : GTree.Aligned T U) (hT : T.Coherent) (hU : U.Coherent)
    (h : ∀ δ : Code Σ' → Bool, Tagged.outcomes (trun δ T.termDer (codeEnv hΓ)) ⊆
      Tagged.outcomes (trun δ U.termDer (codeEnv hΓ))) :
    Refinement TEff.pure Γ₀ Qd Γ T.term U.term A :=
  gtree_read hal hT hU hΓ (codeEnv hΓ) (MixedProofs.codeEnv_separated hΓ) (tsep_codeEnv hΓ) n
    (MixedProofs.codeEnv_bounded hΓ) (tbnd_codeEnv hΓ) h

/-- **A tree against a test-free term** at the canonical input codes. -/
theorem gtree_term_refine {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} (hΓ : Atomic Γ)
    (T : GT Γ A) (hT : T.Coherent) {t : Tm Empty Σ' n} (d : Derivation Σ' Γ₀ Γ t A)
    (ht : TFree t)
    (h : ∀ δ : Code Σ' → Bool, Tagged.outcomes (trun δ T.termDer (codeEnv hΓ)) ⊆
      Tagged.outcomes (trun δ d (codeEnv hΓ))) :
    Refinement TEff.pure Γ₀ Qd Γ T.term t A :=
  gread_TO T hT hΓ (codeEnv hΓ) (MixedProofs.codeEnv_separated hΓ) (tsep_codeEnv hΓ) n
    (MixedProofs.codeEnv_bounded hΓ) (tbnd_codeEnv hΓ) d (indiff_tfree d ht) h

/-- **A test-free term against a tree** at the canonical input codes. -/
theorem term_gtree_refine {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} (hΓ : Atomic Γ)
    (T : GT Γ A) (hT : T.Coherent) {t : Tm Empty Σ' n} (d : Derivation Σ' Γ₀ Γ t A)
    (ht : TFree t)
    (h : ∀ δ : Code Σ' → Bool, Tagged.outcomes (trun δ d (codeEnv hΓ)) ⊆
      Tagged.outcomes (trun δ T.termDer (codeEnv hΓ))) :
    Refinement TEff.pure Γ₀ Qd Γ t T.term A :=
  gread_OT T hT hΓ (codeEnv hΓ) (MixedProofs.codeEnv_separated hΓ) (tsep_codeEnv hΓ) n
    (MixedProofs.codeEnv_bounded hΓ) (tbnd_codeEnv hΓ) d (indiff_tfree d ht) h

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestProofs
