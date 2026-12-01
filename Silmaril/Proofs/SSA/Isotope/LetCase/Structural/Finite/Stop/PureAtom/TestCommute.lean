module

public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlSpine
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TestCommute.Defs

/-! # Native commutation of two independent pure tests

Two independent declared-pure sum tests `e₁`, `e₂` over the same context
commute natively, with arbitrary well-typed residual continuations
(`case_commute`). The continuations may make any requests: the proof never
inspects them, and only renames their payload slots. So each execution runs
the same effects in the same order.

The proof uses a hole form `H` with `H[e₂] = case e₁ (case e₂ a b)
(case e₂ c d)`, in which the inner scrutinees read the hole.
- `letBeta` binds `e₂`.
- `caseEta` and `bindLetCase` split the binding into a case on `e₂`.
- In each branch, the inner scrutinee is the known injection, and case and
  let beta select the residual. Its two payload slots are swapped.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TestCommuteProofs

open LocallyNameless (AbortEquiv Derivation Equiv HasType Pure Refinement Tm)
open Reply (Γ₀)
open Stop.Pure (ValidAt validAt_of_abortEquiv)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε}
set_option backward.isDefEq.respectTransparency false

section Algebra

/-- Swap the two newest slots. -/
@[expose] def swap {n : Nat} : Fin (n + 2) → Fin (n + 2) :=
  Fin.cases 1 (Fin.cases 0 (fun i => i.succ.succ))

/-- Skip the slot below the two newest. -/
@[expose] def skip {n : Nat} : Fin (n + 2) → Fin (n + 3) :=
  Fin.cases 0 (Fin.cases 1 (fun i => i.succ.succ.succ))

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem rename_bsubst_bv {n m k : Nat} (t : Tm Empty Φ n) (ρ : Fin n → Fin m)
    (σ : Fin m → Tm Empty Φ k) (τ : Fin n → Fin k) (h : ∀ i, σ (ρ i) = .bv (τ i)) :
    (t.rename ρ).bsubst σ = t.rename τ := by
  rw [Tm.bsubst_rename, ← Tm.bsubst_bv_eq_rename]
  exact Tm.bsubst_congr h t

/-- The skipping renaming, typed. -/
@[expose] def skipRen {n : Nat} (Γ : BoundCtx (Ty α) n) (Z X Y : Ty α) :
    BoundCtx.Renaming ((Γ.snoc X).snoc Y) (((Γ.snoc Z).snoc X).snoc Y) :=
  ⟨skip, by
    intro i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ i => rfl⟩

end Algebra

section Commute

variable {n : Nat} {Γ : BoundCtx (Ty α) n} {A₁ B₁ A₂ B₂ C : Ty α}

/-- The hole form: the inner scrutinees read the newest slot. -/
@[expose] def hole (e₁ : Tm Empty Φ n) (a b c d : Tm Empty Φ (n + 2)) : Tm Empty Φ (n + 1) :=
  .case (e₁.rename Fin.succ) (.case (.bv 1) (a.rename skip) (b.rename skip))
    (.case (.bv 1) (c.rename skip) (d.rename skip))

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem hole_instantiate (e₁ e₂ : Tm Empty Φ n) (a b c d : Tm Empty Φ (n + 2)) :
    Tm.instantiate (hole e₁ a b c d) e₂ =
      .case e₁ (.case (e₂.rename Fin.succ) a b) (.case (e₂.rename Fin.succ) c d) := by
  have side : ∀ t : Tm Empty Φ (n + 2),
      (t.rename skip).bsubst (Tm.upSub (Tm.upSub (Fin.cases e₂ Tm.bv))) = t := fun t => by
    rw [rename_bsubst_bv t skip _ (fun i => i) (fun i => by
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        cases i using Fin.cases with
        | zero => rfl
        | succ i => rfl)]
    exact Tm.rename_id t
  have top : (e₁.rename Fin.succ).bsubst (Fin.cases e₂ Tm.bv) = e₁ := by
    rw [rename_bsubst_bv e₁ Fin.succ _ (fun i => i) (fun _ => rfl)]
    exact Tm.rename_id e₁
  change Tm.case ((e₁.rename Fin.succ).bsubst (Fin.cases e₂ Tm.bv))
    (Tm.case (Tm.upSub (Fin.cases e₂ Tm.bv) 1) ((a.rename skip).bsubst (Tm.upSub (Tm.upSub _)))
      ((b.rename skip).bsubst (Tm.upSub (Tm.upSub _))))
    (Tm.case (Tm.upSub (Fin.cases e₂ Tm.bv) 1) ((c.rename skip).bsubst (Tm.upSub (Tm.upSub _)))
      ((d.rename skip).bsubst (Tm.upSub (Tm.upSub _)))) = _
  rw [top, side, side, side, side]
  rfl

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem hole_known (e₁ : Tm Empty Φ n) (a b c d : Tm Empty Φ (n + 2)) (v : Tm Empty Φ (n + 1)) :
    Tm.instantiate (Tm.underBinder (hole e₁ a b c d)) v =
      .case (e₁.rename Fin.succ) (.case (Tm.lift v) (a.rename skip) (b.rename skip))
        (.case (Tm.lift v) (c.rename skip) (d.rename skip)) := by
  have side : ∀ t : Tm Empty Φ (n + 2),
      ((Tm.rename (Tm.up (Tm.up (Fin.cases 0 (fun i => i.succ.succ)))) (t.rename skip)).bsubst
        (Tm.upSub (Tm.upSub (Fin.cases v Tm.bv)))) = t.rename skip := fun t => by
    rw [Tm.rename_comp]
    exact rename_bsubst_bv t _ _ skip (fun i => by
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        cases i using Fin.cases with
        | zero => rfl
        | succ i => rfl)
  have top : (Tm.rename (Fin.cases 0 (fun i => i.succ.succ)) (e₁.rename Fin.succ)).bsubst
      (Fin.cases v Tm.bv) = e₁.rename Fin.succ := by
    rw [Tm.rename_comp]
    exact rename_bsubst_bv e₁ _ _ Fin.succ (fun _ => rfl)
  change Tm.case ((Tm.rename (Fin.cases 0 (fun i => i.succ.succ)) (e₁.rename Fin.succ)).bsubst
      (Fin.cases v Tm.bv))
    (Tm.case (Tm.upSub (Fin.cases v Tm.bv) 1)
      ((Tm.rename (Tm.up (Tm.up (Fin.cases 0 (fun i => i.succ.succ)))) (a.rename skip)).bsubst
        (Tm.upSub (Tm.upSub _)))
      ((Tm.rename (Tm.up (Tm.up (Fin.cases 0 (fun i => i.succ.succ)))) (b.rename skip)).bsubst
        (Tm.upSub (Tm.upSub _))))
    (Tm.case (Tm.upSub (Fin.cases v Tm.bv) 1)
      ((Tm.rename (Tm.up (Tm.up (Fin.cases 0 (fun i => i.succ.succ)))) (c.rename skip)).bsubst
        (Tm.upSub (Tm.upSub _)))
      ((Tm.rename (Tm.up (Tm.up (Fin.cases 0 (fun i => i.succ.succ)))) (d.rename skip)).bsubst
        (Tm.upSub (Tm.upSub _)))) = _
  rw [top, side, side, side, side]
  rfl

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem skip_instantiate (t : Tm Empty Φ (n + 2)) :
    Tm.instantiate (t.rename skip) (.bv 1) = t.rename swap := by
  unfold Tm.instantiate
  exact rename_bsubst_bv t skip _ swap (fun i => by
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ i => rfl)

/-- **Native commutation of two independent pure tests.** Arbitrary residual
continuations are kept; only their two payload slots are swapped. -/
theorem case_commute {e₁ e₂ : Tm Empty Φ n} (pe₂ : Pure pe e₂)
    (te₁ : HasType Φ Γ₀ Γ e₁ (.coprod A₁ B₁)) (te₂ : HasType Φ Γ₀ Γ e₂ (.coprod A₂ B₂))
    {a b c d : Tm Empty Φ (n + 2)}
    (ta : HasType Φ Γ₀ ((Γ.snoc A₁).snoc A₂) a C) (tb : HasType Φ Γ₀ ((Γ.snoc A₁).snoc B₂) b C)
    (tc : HasType Φ Γ₀ ((Γ.snoc B₁).snoc A₂) c C) (td : HasType Φ Γ₀ ((Γ.snoc B₁).snoc B₂) d C) :
    Equiv pe Γ₀ Γ
      (.case e₁ (.case (e₂.rename Fin.succ) a b) (.case (e₂.rename Fin.succ) c d))
      (.case e₂ (.case (e₁.rename Fin.succ) (a.rename swap) (c.rename swap))
        (.case (e₁.rename Fin.succ) (b.rename swap) (d.rename swap))) C := by
  let S₂ : Ty α := .coprod A₂ B₂
  have tH : HasType Φ Γ₀ (Γ.snoc S₂) (hole e₁ a b c d) C :=
    .case (te₁.rename (BoundCtx.Renaming.succ Γ S₂))
      (.case (.bv : HasType Φ Γ₀ ((Γ.snoc S₂).snoc A₁) (.bv 1) S₂)
        (ta.rename (skipRen Γ S₂ A₁ A₂)) (tb.rename (skipRen Γ S₂ A₁ B₂)))
      (.case (.bv : HasType Φ Γ₀ ((Γ.snoc S₂).snoc B₁) (.bv 1) S₂)
        (tc.rename (skipRen Γ S₂ B₁ A₂)) (td.rename (skipRen Γ S₂ B₁ B₂)))
  have tuH := tH.underBinder (X := A₂)
  have tuH' := tH.underBinder (X := B₂)
  have inA : HasType Φ Γ₀ (Γ.snoc A₂) (.inl (.bv 0)) S₂ := .inl .bv
  have inB : HasType Φ Γ₀ (Γ.snoc B₂) (.inr (.bv 0)) S₂ := .inr .bv
  -- Bind `e₂` and split it into a case.
  have bind := (Equiv.letBeta pe₂ te₂ tH).symm.trans
    ((Equiv.let₁ (Equiv.caseEta (pureEff := pe) te₂).symm (.refl tH)).trans
      (Equiv.bindLetCase te₂ inA inB tH))
  rw [hole_instantiate] at bind
  have βl := Equiv.letBeta (pureEff := pe) (.inl .bv) inA tuH
  have βr := Equiv.letBeta (pureEff := pe) (.inr .bv) inB tuH'
  rw [hole_known e₁ a b c d (.inl (.bv 0))] at βl
  rw [hole_known e₁ a b c d (.inr (.bv 0))] at βr
  -- Inside each branch, the inner scrutinee is the known injection.
  have tA₂ : HasType Φ Γ₀ ((Γ.snoc A₂).snoc A₁) (.bv 1) A₂ := .bv
  have tA₂' : HasType Φ Γ₀ ((Γ.snoc A₂).snoc B₁) (.bv 1) A₂ := .bv
  have tB₂ : HasType Φ Γ₀ ((Γ.snoc B₂).snoc A₁) (.bv 1) B₂ := .bv
  have tB₂' : HasType Φ Γ₀ ((Γ.snoc B₂).snoc B₁) (.bv 1) B₂ := .bv
  have sa := ta.rename (skipRen Γ A₂ A₁ A₂)
  have sb := tb.rename (skipRen Γ A₂ A₁ B₂)
  have sc := tc.rename (skipRen Γ A₂ B₁ A₂)
  have sd := td.rename (skipRen Γ A₂ B₁ B₂)
  have sa' := ta.rename (skipRen Γ B₂ A₁ A₂)
  have sb' := tb.rename (skipRen Γ B₂ A₁ B₂)
  have sc' := tc.rename (skipRen Γ B₂ B₁ A₂)
  have sd' := td.rename (skipRen Γ B₂ B₁ B₂)
  have ka : Equiv pe Γ₀ ((Γ.snoc A₂).snoc A₁) (.case (.inl (.bv 1)) (a.rename skip) (b.rename skip))
      (a.rename swap) C := by
    have h : Equiv pe Γ₀ ((Γ.snoc A₂).snoc A₁) (.case (.inl (.bv 1)) (a.rename skip) (b.rename skip))
        (Tm.instantiate (a.rename skip) (.bv 1)) C :=
      (Equiv.caseBetaL (pureEff := pe) tA₂ sa sb).trans (Equiv.letBeta .bv tA₂ sa)
    rwa [skip_instantiate] at h
  have kc : Equiv pe Γ₀ ((Γ.snoc A₂).snoc B₁) (.case (.inl (.bv 1)) (c.rename skip) (d.rename skip))
      (c.rename swap) C := by
    have h : Equiv pe Γ₀ ((Γ.snoc A₂).snoc B₁) (.case (.inl (.bv 1)) (c.rename skip) (d.rename skip))
        (Tm.instantiate (c.rename skip) (.bv 1)) C :=
      (Equiv.caseBetaL (pureEff := pe) tA₂' sc sd).trans (Equiv.letBeta .bv tA₂' sc)
    rwa [skip_instantiate] at h
  have kb : Equiv pe Γ₀ ((Γ.snoc B₂).snoc A₁) (.case (.inr (.bv 1)) (a.rename skip) (b.rename skip))
      (b.rename swap) C := by
    have h : Equiv pe Γ₀ ((Γ.snoc B₂).snoc A₁) (.case (.inr (.bv 1)) (a.rename skip) (b.rename skip))
        (Tm.instantiate (b.rename skip) (.bv 1)) C :=
      (Equiv.caseBetaR (pureEff := pe) tB₂ sa' sb').trans (Equiv.letBeta .bv tB₂ sb')
    rwa [skip_instantiate] at h
  have kd : Equiv pe Γ₀ ((Γ.snoc B₂).snoc B₁) (.case (.inr (.bv 1)) (c.rename skip) (d.rename skip))
      (d.rename swap) C := by
    have h : Equiv pe Γ₀ ((Γ.snoc B₂).snoc B₁) (.case (.inr (.bv 1)) (c.rename skip) (d.rename skip))
        (Tm.instantiate (d.rename skip) (.bv 1)) C :=
      (Equiv.caseBetaR (pureEff := pe) tB₂' sc' sd').trans (Equiv.letBeta .bv tB₂' sd')
    rwa [skip_instantiate] at h
  have te₁A := te₁.rename (BoundCtx.Renaming.succ Γ A₂)
  have te₁B := te₁.rename (BoundCtx.Renaming.succ Γ B₂)
  exact bind.trans (Equiv.case (.refl te₂) (βl.trans (Equiv.case (.refl te₁A) ka kc))
    (βr.trans (Equiv.case (.refl te₁B) kb kd)))

end Commute

section Spines

omit [HasEff Φ ε] in
theorem requests_rename : {n m : Nat} → {Δ : BoundCtx (Ty α) n} → {Δ' : BoundCtx (Ty α) m} →
    (W : BoundCtx.Renaming Δ Δ') → (sp : Spine Φ Δ) → (t : Tm Empty Φ sp.size) →
      (sp.requests t).rename W.toFun = (sp.rename W).requests (t.rename (sp.finalRen W).toFun)
  | _, _, _, _, _, .done, _ => rfl
  | _, _, _, _, W, .step g a rest, t => by
    change Tm.let₁ (.op g (a.term.rename W.toFun))
        ((rest.requests t).rename (W.up (instrTrg (τ := Ty α) g)).toFun) =
      Tm.let₁ (.op g ((a.rename W).term)) _
    rw [Symbol.rename_term, requests_rename (W.up (instrTrg (τ := Ty α) g)) rest t]
    rfl

omit [HasEff Φ ε] in
theorem SpineLeaf.rename_term {n m : Nat} {Γ : BoundCtx (Ty α) n} {Γ' : BoundCtx (Ty α) m}
    {C : Ty α} (W : BoundCtx.Renaming Γ Γ') (L : SpineLeaf Φ Γ C) :
    (L.rename W).term = L.term.rename W.toFun :=
  (requests_rename W L.sp L.body).symm

theorem effectful_rename : {n m : Nat} → {Δ : BoundCtx (Ty α) n} → {Δ' : BoundCtx (Ty α) m} →
    (W : BoundCtx.Renaming Δ Δ') → (sp : Spine Φ Δ) → sp.Effectful pe → (sp.rename W).Effectful pe
  | _, _, _, _, _, .done, _ => trivial
  | _, _, _, _, W, .step _ _ rest, h => ⟨h.1, effectful_rename (W.up _) rest h.2⟩

theorem SpineLeaf.ok_rename {n m : Nat} {Γ : BoundCtx (Ty α) n} {Γ' : BoundCtx (Ty α) m}
    {C : Ty α} (W : BoundCtx.Renaming Γ Γ') {L : SpineLeaf Φ Γ C} (h : L.OK pe) :
    (L.rename W).OK pe :=
  ⟨effectful_rename W L.sp h.1, h.2.1.rename _, QueryReplayProofs.prodCalls_rename _ h.2.2⟩

end Spines

section Keys

omit [HasEff Φ ε] in
theorem symbol_rename_injective {n m : Nat} {Δ : BoundCtx (Ty α) n} {Δ' : BoundCtx (Ty α) m}
    (W : BoundCtx.Renaming Δ Δ') (hW : Function.Injective W.toFun) {A : Ty α} :
    ∀ (s t : Symbol Δ A), s.rename W = t.rename W → s = t := by
  intro s
  induction s with
  | var i a h =>
    intro t ht
    cases t with
    | var j b h' =>
      simp only [Symbol.rename, Symbol.var.injEq] at ht
      obtain rfl := hW ht
      rfl
  | unit => intro t _; cases t; rfl
  | pair a b iha ihb =>
    intro t ht
    cases t with
    | pair c d =>
      simp only [Symbol.rename, Symbol.pair.injEq] at ht
      rw [iha c ht.1, ihb d ht.2]
  | inl a ih =>
    intro t ht
    cases t with
    | inl c =>
      simp only [Symbol.rename, Symbol.inl.injEq] at ht
      rw [ih c ht]
    | inr c => simp [Symbol.rename] at ht
  | inr a ih =>
    intro t ht
    cases t with
    | inl c => simp [Symbol.rename] at ht
    | inr c =>
      simp only [Symbol.rename, Symbol.inr.injEq] at ht
      rw [ih c ht]

omit [HasEff Φ ε] in
theorem query_rename_injective {n m : Nat} {Δ : BoundCtx (Ty α) n} {Δ' : BoundCtx (Ty α) m}
    (W : BoundCtx.Renaming Δ Δ') (hW : Function.Injective W.toFun) {k₁ k₂ : Query Φ Δ}
    (h : k₁.rename W = k₂.rename W) : k₁ = k₂ := by
  obtain ⟨f, a⟩ := k₁
  obtain ⟨g, b⟩ := k₂
  simp only [Query.rename, Query.mk.injEq] at h
  obtain ⟨rfl, hab⟩ := h
  rw [symbol_rename_injective W hW a b (eq_of_heq hab)]

variable {n : Nat} {Δ : BoundCtx (Ty α) n}

theorem keysOK_twoTests {k₁ k₂ : Query Φ Δ} {A₁ B₁ A₂ B₂ : Ty α}
    (h₁ : instrTrg (τ := Ty α) k₁.op = .coprod A₁ B₁)
    (h₂ : instrTrg (τ := Ty α) k₂.op = .coprod A₂ B₂) (hp₁ : IsPure pe k₁.op)
    (hp₂ : IsPure pe k₂.op) (hne : k₁ ≠ k₂) : (twoTests k₁ k₂ h₁ h₂).KeysOK pe .root := by
  have fresh : ∀ X : Ty α, (⟨k₂.op, k₂.arg.rename (BoundCtx.Renaming.succ Δ X)⟩ : Query Φ _) ∉
      [branchKey k₁.op k₁.arg X] := fun X h => by
    rw [List.mem_singleton] at h
    exact hne (query_rename_injective (BoundCtx.Renaming.succ Δ X) (Fin.succ_injective _) h).symm
  exact ⟨hp₁, (fun h => by cases h), ⟨hp₂, fresh A₁, trivial, trivial⟩,
    ⟨hp₂, fresh B₁, trivial, trivial⟩⟩

end Keys

section Trees

variable {n : Nat} {Δ : BoundCtx (Ty α) n}

/-- **Reordering two tests with spine leaves.** The opposite order is natively
the given order with each spine leaf's payload slots swapped. -/
theorem twoTests_commute {k₁ k₂ : Query Φ Δ} {A₁ B₁ A₂ B₂ : Ty α}
    (h₁ : instrTrg (τ := Ty α) k₁.op = .coprod A₁ B₁)
    (h₂ : instrTrg (τ := Ty α) k₂.op = .coprod A₂ B₂) (hp₁ : IsPure pe k₁.op) {C : Ty α}
    (G : (twoTests k₂ k₁ h₂ h₁).SpineFill C) :
    Equiv pe Γ₀ Δ ((twoTests k₂ k₁ h₂ h₁).spineTerm G)
      ((twoTests k₁ k₂ h₁ h₂).spineTerm (swapFill k₁ k₂ h₁ h₂ G)) C := by
  have te₁ : HasType Φ Γ₀ Δ (.op k₁.op k₁.arg.term) (.coprod A₁ B₁) :=
    (opDerivation h₁ k₁.arg.derivation).toHasType
  have te₂ : HasType Φ Γ₀ Δ (.op k₂.op k₂.arg.term) (.coprod A₂ B₂) :=
    (opDerivation h₂ k₂.arg.derivation).toHasType
  have lift : ∀ (k : Query Φ Δ) (X : Ty α),
      (Tm.op k.op ((k.arg.rename (BoundCtx.Renaming.succ Δ X)).term) : Tm Empty Φ (n + 1)) =
        (Tm.op k.op k.arg.term).rename Fin.succ := fun k X => by
    rw [Symbol.rename_term]
    rfl
  have E := case_commute (pe := pe) (.op hp₁ (Bool.BoolProofs.symbol_pure k₁.arg)) te₂ te₁
    G.1.1.derivation.toHasType G.1.2.derivation.toHasType G.2.1.derivation.toHasType
    G.2.2.derivation.toHasType
  change Equiv pe Γ₀ Δ (.case (.op k₂.op k₂.arg.term)
      (.case (.op k₁.op ((k₁.arg.rename (BoundCtx.Renaming.succ Δ A₂)).term)) G.1.1.term G.1.2.term)
      (.case (.op k₁.op ((k₁.arg.rename (BoundCtx.Renaming.succ Δ B₂)).term)) G.2.1.term G.2.2.term))
    (.case (.op k₁.op k₁.arg.term)
      (.case (.op k₂.op ((k₂.arg.rename (BoundCtx.Renaming.succ Δ A₁)).term))
        (G.1.1.rename (swapRen Δ A₂ A₁)).term (G.2.1.rename (swapRen Δ B₂ A₁)).term)
      (.case (.op k₂.op ((k₂.arg.rename (BoundCtx.Renaming.succ Δ B₁)).term))
        (G.1.2.rename (swapRen Δ A₂ B₁)).term (G.2.2.rename (swapRen Δ B₂ B₁)).term)) C
  rw [lift k₁ A₂, lift k₁ B₂, lift k₂ A₁, lift k₂ B₁, SpineLeaf.rename_term, SpineLeaf.rename_term,
    SpineLeaf.rename_term, SpineLeaf.rename_term]
  exact E

/-- **Completeness for two pure tests in either order, with spine leaves.**
Each program tests `k₁` and `k₂` in its own order and supplies its own
terminal request spines. -/
theorem commute_iff (hps : PureSum (α := α) (Φ := Φ) pe) {k₁ k₂ : Query Φ Δ} {A₁ B₁ A₂ B₂ : Ty α}
    (h₁ : instrTrg (τ := Ty α) k₁.op = .coprod A₁ B₁)
    (h₂ : instrTrg (τ := Ty α) k₂.op = .coprod A₂ B₂) (hp₁ : IsPure pe k₁.op)
    (hp₂ : IsPure pe k₂.op) (hne : k₁ ≠ k₂) {C : Ty α} (G : (twoTests k₁ k₂ h₁ h₂).SpineFill C)
    (G' : (twoTests k₂ k₁ h₂ h₁).SpineFill C) (hG : (twoTests k₁ k₂ h₁ h₂).SpineOK pe G)
    (hG' : (twoTests k₂ k₁ h₂ h₁).SpineOK pe G') :
    AbortEquiv pe Γ₀ Δ ((twoTests k₁ k₂ h₁ h₂).spineTerm G) ((twoTests k₂ k₁ h₂ h₁).spineTerm G') C ↔
      ValidAt pe ((twoTests k₁ k₂ h₁ h₂).spineDerivation G)
        ((twoTests k₂ k₁ h₂ h₁).spineDerivation G') := by
  refine ⟨fun h => validAt_of_abortEquiv _ _ h, fun h => ?_⟩
  have E := twoTests_commute h₁ h₂ hp₁ (pe := pe) G'
  have hS : (twoTests k₁ k₂ h₁ h₂).SpineOK pe (swapFill k₁ k₂ h₁ h₂ G') :=
    ⟨⟨SpineLeaf.ok_rename _ hG'.1.1, SpineLeaf.ok_rename _ hG'.2.1⟩,
      ⟨SpineLeaf.ok_rename _ hG'.1.2, SpineLeaf.ok_rename _ hG'.2.2⟩⟩
  have valid : ValidAt pe ((twoTests k₁ k₂ h₁ h₂).spineDerivation G)
      ((twoTests k₁ k₂ h₁ h₂).spineDerivation (swapFill k₁ k₂ h₁ h₂ G')) :=
    Bool.BoolProofs.validAt_trans h (validAt_of_abortEquiv _ _ (.equiv E))
  have core := (ControlSpineProofs.spine_iff hps (twoTests k₁ k₂ h₁ h₂) G _
    (keysOK_twoTests h₁ h₂ hp₁ hp₂ hne) hG hS).mpr valid
  have N : AbortEquiv pe Γ₀ Δ _ _ C := .equiv E.symm
  exact core.trans N

end Trees

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TestCommuteProofs
