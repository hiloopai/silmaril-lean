module

public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.BTreeRead

/-! # Proofs: opening a built request body at a reply shape

`open_built`: for any reply shape `s`, opening the built body
`elimAt R (Γ, x : R) 0 (k renamed)` at `s` (substituting the shape's value for
the whole reply `x`, `Shape.open`) is **derivably** the shape's continuation
`k s`. The general form `elimAt_open` evaluates an elimination under any typed
substitution `θ` whose scrutinee is a shape value `s.symbol` over some pure
`μ`: case beta at a sum, pair beta and let beta at a product, nothing at unit
and atoms; `extSubst` is the substitution reached inside the elimination.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestProofs

open LocallyNameless (Derivation Equiv HasType Pure Refinement Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open PreProd (PrSig PTy)
open PreProdProofs (mem_oeval oeval_error)
open MixedProofs (CSeparated CBounded mem_pending mem_pure)
open LocallyNameless (AbortEquiv)
open PreTest

set_option backward.isDefEq.respectTransparency false

variable {α : Type} {K : Type} {G : Type} {gsrc : G → Ty α} {gtrg : G → PTy α} {P : K → Type}
  {src trg : K → Ty α} {a₀ : α}

local notation "Σ'" => TSig G gsrc gtrg K P src trg a₀
local notation "BT" => BTree G gsrc gtrg K P src trg a₀

theorem symbol_rename_term {n m : Nat} {Δ : BoundCtx (Ty α) n} {Δ' : BoundCtx (Ty α) m}
    (w : BoundCtx.Renaming Δ Δ') {A : Ty α} (v : Symbol Δ A) :
    ((v.rename w).term : Tm Empty Σ' m) = (v.term : Tm Empty Σ' n).rename w.toFun := by
  induction v with
  | var => rfl
  | unit => rfl
  | pair a b iha ihb => exact congrArg₂ Tm.pair iha ihb
  | inl a ih => exact congrArg Tm.inl ih
  | inr b ih => exact congrArg Tm.inr ih

theorem symbol_bsubst_pure {n m : Nat} {Δ : BoundCtx (Ty α) n} {A : Ty α} (v : Symbol Δ A)
    (μ : Fin n → Tm Empty Σ' m) (hμ : ∀ j, Pure TEff.pure (μ j)) :
    Pure TEff.pure ((v.term : Tm Empty Σ' n).bsubst μ) := by
  induction v with
  | var i _ _ => exact hμ i
  | unit => exact .unit
  | pair _ _ iha ihb => exact .pair iha ihb
  | inl _ ih => exact .inl ih
  | inr _ ih => exact .inr ih

theorem inst_upSub {n m : Nat} (L : Tm Empty Σ' (n + 1)) (θ : Fin n → Tm Empty Σ' m)
    (W : Tm Empty Σ' m) : (L.bsubst (Tm.upSub θ)).instantiate W = L.bsubst (Fin.cases W θ) := by
  rw [Tm.instantiate, Tm.bsubst_comp]
  apply Tm.bsubst_congr
  intro i
  cases i using Fin.cases with
  | zero => rfl
  | succ j => exact PreFinProofs.lift_instantiate (θ j) W

theorem upSub_comp_cases {n m : Nat} (M : Tm Empty Σ' (n + 2)) (θ : Fin n → Tm Empty Σ' m)
    (V : Tm Empty Σ' m) :
    (M.bsubst (Tm.upSub (Tm.upSub θ))).bsubst (Tm.upSub (Fin.cases V Tm.bv)) =
      M.bsubst (Tm.upSub (Fin.cases V θ)) := by
  rw [Tm.bsubst_comp]
  apply Tm.bsubst_congr
  intro i
  cases i using Fin.cases with
  | zero => rfl
  | succ j =>
    change (Tm.bsubst (Tm.upSub (Fin.cases V Tm.bv)) (Tm.upSub θ j).lift) = _
    rw [Tm.bsubst_lift]
    cases j using Fin.cases with
    | zero => rfl
    | succ j =>
      change ((θ j).lift.instantiate V).lift = (θ j).lift
      rw [PreFinProofs.lift_instantiate]

theorem upSub_typed {n m : Nat} {Δ : BoundCtx (Ty α) n} {Θ : BoundCtx (Ty α) m}
    {θ : Fin n → Tm Empty Σ' m} (hθ : ∀ j, HasType Σ' Γ₀ Θ (θ j) (Δ.get j)) (X : Ty α) :
    ∀ j, HasType Σ' Γ₀ (Θ.snoc X) (Tm.upSub θ j) ((Δ.snoc X).get j) := fun j => by
  cases j using Fin.cases with
  | zero => exact .bv
  | succ j => exact (hθ j).lift

theorem elimAt_hasType {A : Ty α} : ∀ (X : Ty α) {m : Nat} (Δ : BoundCtx (Ty α) m) (i : Fin m),
    Δ.get i = X → ∀ {k : (s : Shape X) → Tm Empty Σ' (s.elimCtx Δ).1},
    (∀ s, HasType Σ' Γ₀ (s.elimCtx Δ).2 (k s) A) → HasType Σ' Γ₀ Δ (elimAt X Δ i k) A
  | .base a, _, _, _, _, _, h => h (.atom a)
  | .unit, _, _, _, _, _, h => h .unit
  | .empty, _, _, i, hi, _, _ => .abort (varDerivation i hi).toHasType
  | .coprod X Y, _, Δ, i, hi, _, h =>
    .case (varDerivation i hi).toHasType (elimAt_hasType X (Δ.snoc X) 0 rfl (fun s => h (.inl s)))
      (elimAt_hasType Y (Δ.snoc Y) 0 rfl (fun s => h (.inr s)))
  | .product X Y, _, Δ, i, hi, _, h =>
    .let₂ (varDerivation i hi).toHasType (elimAt_hasType Y ((Δ.snoc X).snoc Y) 0 rfl (fun s₂ =>
      elimAt_hasType X _ (pairFst s₂ Δ) (pairFst_typed s₂ Δ) (fun s₁ => h (.pair s₁ s₂))))

/-- The substitution reached inside a shape's elimination when the eliminated
slot holds the shape's value `s.symbol` over `μ`. -/
@[expose] def extSubst : {R : Ty α} → (s : Shape R) → {n m k : Nat} → (Γ' : BoundCtx (Ty α) n) →
    (Δ : BoundCtx (Ty α) m) → (Fin m → Tm Empty Σ' k) → (Fin (s.extend Γ').1 → Tm Empty Σ' k) →
    Fin (s.elimCtx Δ).1 → Tm Empty Σ' k
  | _, .atom _, _, _, _, _, _, θ, _ => θ
  | _, .unit, _, _, _, _, _, θ, _ => θ
  | _, @Shape.inl _ A _ s, _, _, _, Γ', Δ, θ, μ =>
    extSubst s Γ' (Δ.snoc A) (Fin.cases ((s.symbol Γ').term.bsubst μ) θ) μ
  | _, @Shape.inr _ _ B s, _, _, _, Γ', Δ, θ, μ =>
    extSubst s Γ' (Δ.snoc B) (Fin.cases ((s.symbol Γ').term.bsubst μ) θ) μ
  | _, @Shape.pair _ A B s₁ s₂, _, _, _, Γ', Δ, θ, μ =>
    extSubst s₁ (s₂.extend Γ').2 (s₂.elimCtx ((Δ.snoc A).snoc B)).2
      (extSubst s₂ Γ' ((Δ.snoc A).snoc B)
        (Fin.cases ((s₂.symbol Γ').term.bsubst (fun j => μ ((s₁.weaken _).toFun j)))
          (Fin.cases ((s₁.symbol (s₂.extend Γ').2).term.bsubst μ) θ))
        (fun j => μ ((s₁.weaken _).toFun j))) μ

theorem extSubst_wk {R : Ty α} (s : Shape R) : ∀ {n m k : Nat} (Γ' : BoundCtx (Ty α) n)
    (Δ : BoundCtx (Ty α) m) (θ : Fin m → Tm Empty Σ' k) (μ : Fin (s.extend Γ').1 → Tm Empty Σ' k)
    (j : Fin m), extSubst s Γ' Δ θ μ ((s.elimWk Δ).toFun j) = θ j := by
  induction s with
  | atom => intro _ _ _ _ _ _ _ _; rfl
  | unit => intro _ _ _ _ _ _ _ _; rfl
  | @inl A B s ih => intro _ _ _ Γ' Δ θ μ j; exact ih Γ' (Δ.snoc A) _ μ j.succ
  | @inr A B s ih => intro _ _ _ Γ' Δ θ μ j; exact ih Γ' (Δ.snoc B) _ μ j.succ
  | @pair A B s₁ s₂ ih₁ ih₂ =>
    intro _ _ _ Γ' Δ θ μ j
    exact (ih₁ _ _ _ μ _).trans (ih₂ Γ' ((Δ.snoc A).snoc B) _ _ j.succ.succ)

theorem extSubst_typed {R : Ty α} (s : Shape R) : ∀ {n m k : Nat} (Γ' : BoundCtx (Ty α) n)
    (Δ : BoundCtx (Ty α) m) {Θ : BoundCtx (Ty α) k} (θ : Fin m → Tm Empty Σ' k)
    (μ : Fin (s.extend Γ').1 → Tm Empty Σ' k), (∀ j, HasType Σ' Γ₀ Θ (θ j) (Δ.get j)) →
    (∀ j, HasType Σ' Γ₀ Θ (μ j) ((s.extend Γ').2.get j)) →
    ∀ j, HasType Σ' Γ₀ Θ (extSubst s Γ' Δ θ μ j) ((s.elimCtx Δ).2.get j) := by
  induction s with
  | atom => intro _ _ _ _ _ _ _ _ hθ _; exact hθ
  | unit => intro _ _ _ _ _ _ _ _ hθ _; exact hθ
  | @inl A B s ih =>
    intro _ _ _ Γ' Δ Θ θ μ hθ hμ
    refine ih Γ' (Δ.snoc A) _ μ (fun j => ?_) hμ
    cases j using Fin.cases with
    | zero => exact (symbol_typed (Φ := Σ') (s.symbol Γ')).bsubst hμ
    | succ j => exact hθ j
  | @inr A B s ih =>
    intro _ _ _ Γ' Δ Θ θ μ hθ hμ
    refine ih Γ' (Δ.snoc B) _ μ (fun j => ?_) hμ
    cases j using Fin.cases with
    | zero => exact (symbol_typed (Φ := Σ') (s.symbol Γ')).bsubst hμ
    | succ j => exact hθ j
  | @pair A B s₁ s₂ ih₁ ih₂ =>
    intro _ _ _ Γ' Δ Θ θ μ hθ hμ
    have hμ₂ : ∀ j, HasType Σ' Γ₀ Θ (μ ((s₁.weaken _).toFun j)) ((s₂.extend Γ').2.get j) :=
      fun j => by
        have := hμ ((s₁.weaken (s₂.extend Γ').2).toFun j)
        change HasType Σ' Γ₀ Θ _ ((s₁.extend (s₂.extend Γ').2).2.get
          ((s₁.weaken (s₂.extend Γ').2).toFun j)) at this
        rwa [(s₁.weaken _).typed j] at this
    refine ih₁ (s₂.extend Γ').2 _ _ μ (ih₂ Γ' ((Δ.snoc A).snoc B) _ _ (fun j => ?_) hμ₂) hμ
    cases j using Fin.cases with
    | zero => exact (symbol_typed (Φ := Σ') (s₂.symbol Γ')).bsubst hμ₂
    | succ j =>
      cases j using Fin.cases with
      | zero => exact (symbol_typed (Φ := Σ') (s₁.symbol (s₂.extend Γ').2)).bsubst hμ
      | succ j => exact hθ j

theorem extSubst_ren {R : Ty α} (s : Shape R) : ∀ {n m k : Nat} (Γ' : BoundCtx (Ty α) n)
    (Δ : BoundCtx (Ty α) m) (r : BoundCtx.Renaming Γ' Δ) (i : Fin m) (hi : Δ.get i = R)
    (θ : Fin m → Tm Empty Σ' k) (μ : Fin (s.extend Γ').1 → Tm Empty Σ' k),
    (∀ j, θ (r.toFun j) = μ ((s.weaken Γ').toFun j)) → θ i = (s.symbol Γ').term.bsubst μ →
    ∀ j, extSubst s Γ' Δ θ μ ((s.elimRen r i hi).toFun j) = μ j := by
  induction s with
  | atom a =>
    intro _ _ _ Γ' Δ r i hi θ μ hr hv j
    cases j using Fin.cases with
    | zero => exact hv
    | succ j => exact hr j
  | unit => intro _ _ _ Γ' Δ r i hi θ μ hr hv j; exact hr j
  | @inl A B s ih =>
    intro _ _ _ Γ' Δ r i hi θ μ hr hv j
    exact ih Γ' (Δ.snoc A) (r.comp (BoundCtx.Renaming.succ Δ A)) 0 rfl _ μ (fun j => hr j) rfl j
  | @inr A B s ih =>
    intro _ _ _ Γ' Δ r i hi θ μ hr hv j
    exact ih Γ' (Δ.snoc B) (r.comp (BoundCtx.Renaming.succ Δ B)) 0 rfl _ μ (fun j => hr j) rfl j
  | @pair A B s₁ s₂ ih₁ ih₂ =>
    intro _ _ _ Γ' Δ r i hi θ μ hr hv j
    refine ih₁ (s₂.extend Γ').2 (s₂.elimCtx ((Δ.snoc A).snoc B)).2 _ (pairFst s₂ Δ)
      (pairFst_typed s₂ Δ) _ μ (fun j' => ?_) ?_ j
    · exact ih₂ Γ' ((Δ.snoc A).snoc B)
        ((r.comp (BoundCtx.Renaming.succ Δ A)).comp (BoundCtx.Renaming.succ (Δ.snoc A) B)) 0 rfl _
        (fun j => μ ((s₁.weaken _).toFun j)) (fun j => hr j) rfl j'
    · exact extSubst_wk s₂ Γ' _ _ _ 1

/-- **An elimination at a shape value**: under a typed substitution whose
scrutinee is `s.symbol` over a pure `μ`, an elimination is derivably its
continuation for `s`, under `extSubst`. -/
theorem elimAt_open {A : Ty α} {X : Ty α} (s : Shape X) : ∀ {n m k : Nat}
    (Γ' : BoundCtx (Ty α) n) (Δ : BoundCtx (Ty α) m) {Θ : BoundCtx (Ty α) k} (i : Fin m),
    Δ.get i = X → ∀ (kk : (s : Shape X) → Tm Empty Σ' (s.elimCtx Δ).1),
    (∀ s, HasType Σ' Γ₀ (s.elimCtx Δ).2 (kk s) A) → ∀ (θ : Fin m → Tm Empty Σ' k),
    (∀ j, HasType Σ' Γ₀ Θ (θ j) (Δ.get j)) → ∀ (μ : Fin (s.extend Γ').1 → Tm Empty Σ' k),
    (∀ j, HasType Σ' Γ₀ Θ (μ j) ((s.extend Γ').2.get j)) → (∀ j, Pure TEff.pure (μ j)) →
    θ i = (s.symbol Γ').term.bsubst μ →
    Equiv TEff.pure Γ₀ Θ ((elimAt X Δ i kk).bsubst θ) ((kk s).bsubst (extSubst s Γ' Δ θ μ)) A := by
  induction s with
  | atom a =>
    intro n m k Γ' Δ Θ i hi kk dk θ hθ μ hμ hμp hv
    exact .refl ((dk (.atom a)).bsubst hθ)
  | unit =>
    intro n m k Γ' Δ Θ i hi kk dk θ hθ μ hμ hμp hv
    exact .refl ((dk .unit).bsubst hθ)
  | @inl A' B' s ih =>
    intro n m k Γ' Δ Θ i hi kk dk θ hθ μ hμ hμp hv
    have hW : HasType Σ' Γ₀ Θ ((s.symbol Γ').term.bsubst μ) A' :=
      (symbol_typed (Φ := Σ') (s.symbol Γ')).bsubst hμ
    have hvi : θ i = .inl ((s.symbol Γ').term.bsubst μ) := hv
    have hL := (elimAt_hasType A' (Δ.snoc A') 0 rfl (fun s => dk (.inl s))).bsubst (upSub_typed hθ A')
    have hR := (elimAt_hasType B' (Δ.snoc B') 0 rfl (fun s => dk (.inr s))).bsubst (upSub_typed hθ B')
    change Equiv _ _ _ (Tm.case (θ i) _ _) _ _
    rw [hvi]
    have e1 := Equiv.caseBetaL (pureEff := TEff.pure) hW hL hR
    have e2 := Equiv.letBeta (pureEff := TEff.pure) (symbol_bsubst_pure _ μ hμp) hW hL
    rw [inst_upSub] at e2
    have hθ' : ∀ j, HasType Σ' Γ₀ Θ (Fin.cases ((s.symbol Γ').term.bsubst μ) θ j)
        ((Δ.snoc A').get j) := fun j => by
      cases j using Fin.cases with
      | zero => exact hW
      | succ j => exact hθ j
    exact e1.trans (e2.trans (ih Γ' (Δ.snoc A') 0 rfl (fun s => kk (.inl s)) (fun s => dk (.inl s))
      _ hθ' μ hμ hμp rfl))
  | @inr A' B' s ih =>
    intro n m k Γ' Δ Θ i hi kk dk θ hθ μ hμ hμp hv
    have hW : HasType Σ' Γ₀ Θ ((s.symbol Γ').term.bsubst μ) B' :=
      (symbol_typed (Φ := Σ') (s.symbol Γ')).bsubst hμ
    have hvi : θ i = .inr ((s.symbol Γ').term.bsubst μ) := hv
    have hL := (elimAt_hasType A' (Δ.snoc A') 0 rfl (fun s => dk (.inl s))).bsubst (upSub_typed hθ A')
    have hR := (elimAt_hasType B' (Δ.snoc B') 0 rfl (fun s => dk (.inr s))).bsubst (upSub_typed hθ B')
    change Equiv _ _ _ (Tm.case (θ i) _ _) _ _
    rw [hvi]
    have e1 := Equiv.caseBetaR (pureEff := TEff.pure) hW hL hR
    have e2 := Equiv.letBeta (pureEff := TEff.pure) (symbol_bsubst_pure _ μ hμp) hW hR
    rw [inst_upSub] at e2
    have hθ' : ∀ j, HasType Σ' Γ₀ Θ (Fin.cases ((s.symbol Γ').term.bsubst μ) θ j)
        ((Δ.snoc B').get j) := fun j => by
      cases j using Fin.cases with
      | zero => exact hW
      | succ j => exact hθ j
    exact e1.trans (e2.trans (ih Γ' (Δ.snoc B') 0 rfl (fun s => kk (.inr s)) (fun s => dk (.inr s))
      _ hθ' μ hμ hμp rfl))
  | @pair A' B' s₁ s₂ ih₁ ih₂ =>
    intro n m k Γ' Δ Θ i hi kk dk θ hθ μ hμ hμp hv
    let μ₂ : Fin (s₂.extend Γ').1 → Tm Empty Σ' k := fun j => μ ((s₁.weaken _).toFun j)
    have hμ₂ : ∀ j, HasType Σ' Γ₀ Θ (μ₂ j) ((s₂.extend Γ').2.get j) := fun j => by
      have := hμ ((s₁.weaken (s₂.extend Γ').2).toFun j)
      change HasType Σ' Γ₀ Θ _ ((s₁.extend (s₂.extend Γ').2).2.get
        ((s₁.weaken (s₂.extend Γ').2).toFun j)) at this
      rwa [(s₁.weaken _).typed j] at this
    have hV₁ : HasType Σ' Γ₀ Θ ((s₁.symbol (s₂.extend Γ').2).term.bsubst μ) A' :=
      (symbol_typed (Φ := Σ') (s₁.symbol _)).bsubst hμ
    have hV₂ : HasType Σ' Γ₀ Θ ((s₂.symbol Γ').term.bsubst μ₂) B' :=
      (symbol_typed (Φ := Σ') (s₂.symbol Γ')).bsubst hμ₂
    have hvi : θ i = .pair ((s₁.symbol (s₂.extend Γ').2).term.bsubst μ)
        ((s₂.symbol Γ').term.bsubst μ₂) := by
      rw [hv]
      change Tm.pair _ ((((s₂.symbol Γ').rename (s₁.weaken _)).term : Tm Empty Σ' _).bsubst μ) = _
      rw [symbol_rename_term, Tm.bsubst_rename]
    have hM := elimAt_hasType B' ((Δ.snoc A').snoc B') 0 rfl (fun s₂' =>
      elimAt_hasType A' _ (pairFst s₂' Δ) (pairFst_typed s₂' Δ) (fun s₁' => dk (.pair s₁' s₂')))
    change Equiv _ _ _ (Tm.let₂ (θ i) _) _ _
    rw [hvi]
    have e1 := Equiv.pairBeta (pureEff := TEff.pure) hV₁ hV₂
      (hM.bsubst (upSub_typed (upSub_typed hθ A') B'))
    have hθ₁ : ∀ j, HasType Σ' Γ₀ Θ (Fin.cases ((s₁.symbol (s₂.extend Γ').2).term.bsubst μ) θ j)
        ((Δ.snoc A').get j) := fun j => by
      cases j using Fin.cases with
      | zero => exact hV₁
      | succ j => exact hθ j
    have hθ₂ : ∀ j, HasType Σ' Γ₀ Θ (Fin.cases ((s₂.symbol Γ').term.bsubst μ₂)
        (Fin.cases ((s₁.symbol (s₂.extend Γ').2).term.bsubst μ) θ) j)
        (((Δ.snoc A').snoc B').get j) := fun j => by
      cases j using Fin.cases with
      | zero => exact hV₂
      | succ j => exact hθ₁ j
    have hM'' := hM.bsubst (upSub_typed hθ₁ B')
    have e2 := Equiv.letBeta (pureEff := TEff.pure) (symbol_bsubst_pure _ μ hμp) hV₁
      (.let₁ hV₂.lift (hM.bsubst (upSub_typed (upSub_typed hθ A') B')))
    have r2 : ∀ (M : Tm Empty Σ' (m + 2)),
        Tm.instantiate (Tm.let₁ ((s₂.symbol Γ').term.bsubst μ₂).lift
          (M.bsubst (Tm.upSub (Tm.upSub θ)))) ((s₁.symbol (s₂.extend Γ').2).term.bsubst μ) =
        Tm.let₁ ((s₂.symbol Γ').term.bsubst μ₂)
          (M.bsubst (Tm.upSub (Fin.cases ((s₁.symbol (s₂.extend Γ').2).term.bsubst μ) θ))) := by
      intro M
      change Tm.let₁ (((s₂.symbol Γ').term.bsubst μ₂).lift.instantiate _)
        ((M.bsubst (Tm.upSub (Tm.upSub θ))).bsubst (Tm.upSub (Fin.cases _ Tm.bv))) = _
      rw [PreFinProofs.lift_instantiate, upSub_comp_cases]
    rw [r2] at e2
    have e3 := Equiv.letBeta (pureEff := TEff.pure) (symbol_bsubst_pure _ μ₂ (fun j => hμp _)) hV₂
      hM''
    rw [inst_upSub] at e3
    have i2 := ih₂ Γ' ((Δ.snoc A').snoc B') 0 rfl
      (fun s₂' => elimAt A' _ (pairFst s₂' Δ) (fun s₁' => kk (.pair s₁' s₂')))
      (fun s₂' => elimAt_hasType A' _ (pairFst s₂' Δ) (pairFst_typed s₂' Δ)
        (fun s₁' => dk (.pair s₁' s₂'))) _ hθ₂ μ₂ hμ₂ (fun j => hμp _) rfl
    have i1 := ih₁ (s₂.extend Γ').2 _ (pairFst s₂ Δ) (pairFst_typed s₂ Δ)
      (fun s₁' => kk (.pair s₁' s₂)) (fun s₁' => dk (.pair s₁' s₂)) _
      (extSubst_typed s₂ Γ' _ _ μ₂ hθ₂ hμ₂) μ hμ hμp (extSubst_wk s₂ Γ' _ _ μ₂ 1)
    exact e1.trans (e2.trans (e3.trans (i2.trans i1)))

/-- **Opening a built body at a reply shape** is derivably that shape's
continuation. -/
theorem open_built {n : Nat} {Γ : BoundCtx (Ty α) n} {A R : Ty α}
    (k : (s : Shape R) → Tm Empty Σ' (s.extend Γ).1)
    (dk : ∀ s, HasType Σ' Γ₀ (s.extend Γ).2 (k s) A) (s : Shape R) :
    Equiv TEff.pure Γ₀ (s.extend Γ).2
      (s.open Γ (elimAt R (Γ.snoc R) 0 (fun s' => (k s').rename (BTree.contRen s').toFun))) (k s) A := by
  have hσ : ∀ j, HasType Σ' Γ₀ (s.extend Γ).2
      ((Fin.cases (s.symbol Γ).term (fun i => .bv ((s.weaken Γ).toFun i)) :
        Fin (n + 1) → Tm Empty Σ' _) j) ((Γ.snoc R).get j) := fun j => by
    cases j using Fin.cases with
    | zero => exact symbol_typed (s.symbol Γ)
    | succ j =>
      change HasType Σ' Γ₀ (s.extend Γ).2 (.bv ((s.weaken Γ).toFun j)) (Γ.get j)
      rw [← (s.weaken Γ).typed j]
      exact .bv
  have h := elimAt_open s Γ (Γ.snoc R) 0 rfl (fun s' => (k s').rename (BTree.contRen s').toFun)
    (fun s' => (dk s').rename (BTree.contRen s')) _ hσ Tm.bv (fun _ => .bv) (fun _ => .bv)
    (by rw [Tm.bsubst_id]; rfl)
  rw [Tm.bsubst_rename] at h
  have e : ∀ j, extSubst s Γ (Γ.snoc R)
      (Fin.cases (s.symbol Γ).term (fun i => .bv ((s.weaken Γ).toFun i))) Tm.bv
      ((BTree.contRen s).toFun j) = (Tm.bv j : Tm Empty Σ' _) :=
    extSubst_ren s Γ (Γ.snoc R) _ 0 rfl _ Tm.bv (fun _ => rfl) (by rw [Tm.bsubst_id]; rfl)
  rw [Tm.bsubst_congr e, Tm.bsubst_id] at h
  exact h

/-! ## Readback of independent trees with opaque test-free leaves -/

section Main

variable [∀ k, Preorder (P k)]

local notation "Qd" => Ordered.caseTheory (tTheory (G := G) (gsrc := gsrc) (gtrg := gtrg)
  (K := K) (P := P) (src := src) (trg := trg) (a₀ := a₀))

omit [∀ k, Preorder (P k)] in
private theorem of_mul_ne_one₇ (e : CEvent α Σ') (w : FreeMonoid (CEvent α Σ')) :
    FreeMonoid.of e * w ≠ 1 := by
  intro h
  have := congrArg FreeMonoid.toList h
  simp at this

omit [∀ k, Preorder (P k)] in
/-- The built body of a request node, typed. -/
theorem body_hasType {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} {k : K}
    (next : (s : Shape (trg k)) → BT (s.extend Γ).2 A) :
    HasType Σ' Γ₀ (Γ.snoc (trg k))
      (elimAt (trg k) (Γ.snoc (trg k)) 0 (fun s => (next s).term.rename (BTree.contRen s).toFun)) A :=
  (elimDer (trg k) (Γ.snoc (trg k)) 0 rfl (fun s => (next s).termDer.rename (BTree.contRen s))).toHasType

/-- **Readback of two independent trees with re-tests through requests and
opaque test-free leaves**, along a partial assignment of test answers. -/
theorem bread : (fuel : Nat) → {n : Nat} → {Γ : BoundCtx (Ty α) n} → {A : Ty α} →
    (T U : BT Γ A) → T.size + U.size ≤ fuel → GoodB T → GoodB U → Atomic Γ →
    (ρ : BoundEnv (CVal α Σ') Γ) → CSeparated ρ → TSep ρ → (N : Nat) → CBounded ρ N → TBnd ρ N →
    (π : Code Σ' → Option Bool) → (∀ c b, π c = some b → ∃ m < N, c = Code.input m) →
    T.TAvoid (Known ρ π) → U.TAvoid (Known ρ π) →
    (∀ δ, Cons π δ → Tagged.outcomes (trun δ T.termDer ρ) ⊆
      Tagged.outcomes (trun δ U.termDer ρ)) →
    Refinement TEff.pure Γ₀ Qd Γ T.term U.term A := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ T U hs; exact absurd (size_posB T) (by omega)
  | succ fuel ih =>
  intro n Γ A T U hs gT gU hΓ ρ sep tsep N bnd tbnd π hπ aT aU h
  classical
  have split : ∀ (x : Fin n) (hx : Γ.get x = .base a₀), ¬ Known ρ π x →
      (∀ b, (T.pruneSlot x b).size + (U.pruneSlot x b).size ≤ fuel) →
      Refinement TEff.pure Γ₀ Qd Γ T.term U.term A := by
    intro x hx hnk hsz
    let cx := codeOf ρ x hx
    have hnone : π cx = none := by
      cases e : π cx with
      | none => rfl
      | some b => exact absurd ⟨hx, by simp [cx, e]⟩ hnk
    have branch : ∀ b : Bool, Refinement TEff.pure Γ₀ Qd Γ (T.pruneSlot x b).term
        (U.pruneSlot x b).term A := by
      intro b
      let π' : Code Σ' → Option Bool := fun c => if c = cx then some b else π c
      have cons_back : ∀ δ, Cons π' δ → Cons π δ := fun δ hc c b' e => by
        by_cases hcx : c = cx
        · subst hcx; rw [hnone] at e; cases e
        · exact hc c b' (by simp [π', hcx, e])
      have cons_x : ∀ δ, Cons π' δ → δ cx = b := fun δ hc => hc cx b (by simp [π'])
      have known' : ∀ i, Known ρ π' i → Known ρ π i ∨ i = x := fun i hk => by
        obtain ⟨hi, hs'⟩ := hk
        by_cases hcx : codeOf ρ i hi = cx
        · exact Or.inr (tsep i x a₀ hi hx hcx)
        · exact Or.inl ⟨hi, by simpa [π', hcx] using hs'⟩
      refine ih (T.pruneSlot x b) (U.pruneSlot x b) (hsz b) (goodB_prune T x b gT)
        (goodB_prune U x b gU) hΓ ρ sep tsep N bnd tbnd π' ?_
        (avoid_monoB _ known' (avoid_pruneB T x b aT))
        (avoid_monoB _ known' (avoid_pruneB U x b aU)) (fun δ hc => ?_)
      · intro c b' e
        by_cases hcx : c = cx
        · obtain ⟨m, hm, em⟩ := tbnd x a₀ hx
          exact ⟨m, hm, hcx.trans em⟩
        · exact hπ c b' (by simpa [π', hcx] using e)
      · rw [← run_splitB δ x hx T gT ρ b (cons_x δ hc), ← run_splitB δ x hx U gU ρ b (cons_x δ hc)]
        exact h δ (cons_back δ hc)
    exact split_reassembleB x hx T U gT gU (branch true) (branch false)
  have δ0 := cons_extend π
  have hπ' : ∀ (R : Ty α) (s : Shape R), ∀ c b, π c = some b →
      ∃ m < N + MixedProofs.shapeSize s, c = Code.input m := fun _ _ c b e => by
    obtain ⟨m, hm, em⟩ := hπ c b e
    exact ⟨m, by omega, em⟩
  cases T with
  | test x hx L R =>
    exact split x hx aT.1 (fun b => by
      have := size_prune_testB x hx L R b
      have := size_pruneB U x b
      omega)
  | leaf d =>
    have h1 : (BTree.leaf d : BT Γ A).size = 1 := rfl
    cases U with
    | test x hx L R =>
      exact split x hx aU.1 (fun b => by
        have := size_prune_testB x hx L R b
        have : ((BTree.leaf d : BT Γ A).pruneSlot x b).size = 1 := rfl
        omega)
    | leaf e =>
      have hi := h _ δ0
      change Tagged.outcomes (trun _ d ρ) ⊆ Tagged.outcomes (trun _ e ρ) at hi
      rw [gT _ ρ, gU _ ρ] at hi
      exact refine_mono_test (refine_sep hΓ d e ρ sep N bnd hi)
    | req k p v next =>
      -- An opaque leaf against a generic request: expose the leaf's head.
      have hd : Indiff d := gT
      obtain ⟨u, ph, hu⟩ := leaf_head hΓ d
      have hdu := indiff_congr d ph.typing hu hd
      have hle : Tagged.outcomes (PreProd.ocrun ph.typing ρ) ⊆
          Tagged.outcomes (trun (fun c => (π c).getD false)
            (.let₁ (.op (f := (TSig.eprim k p : Σ')) v.derivation)
              (elimDer (trg k) (Γ.snoc (trg k)) 0 rfl
                (fun s => (next s).termDer.rename (BTree.contRen s)))) ρ) := by
        rw [← hdu (fun c => (π c).getD false) ρ,
          ← trun_of_abortEquiv _ d ph.typing (abortEquiv_mono hu) ρ]
        exact h _ δ0
      rw [trun_requestF] at hle
      cases ph with
      | ret w =>
        exfalso
        have hm := hle (by
          rw [PHead.typing, PreProdProofs.ocrun_free]; exact mem_pure.mpr ⟨rfl, rfl⟩)
        exact ok_not_req hm
      | @request _ _ _ f hf arg body' typed' next'' heads replay =>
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
          have incl : ∀ δ, Cons π δ → Tagged.outcomes
              (trun δ (.let₁ (.op (f := (TSig.eprim k qf : Σ')) arg.derivation) typed') ρ) ⊆
              Tagged.outcomes (trun δ (.let₁ (.op (f := (TSig.eprim k p : Σ')) arg.derivation)
                (elimDer (trg k) (Γ.snoc (trg k)) 0 rfl
                  (fun s => (next s).termDer.rename (BTree.contRen s)))) ρ) :=
            fun δ hc => by
              rw [← trun_of_abortEquiv δ d _ (abortEquiv_mono hu) ρ]
              exact h δ hc
          refine (refine_of_false hu).trans (request_reassemble k hp'' arg typed'.toHasType
            (body_hasType next) (fun s => ?_))
          obtain ⟨dob'⟩ := Derivation.ofHasType (s.open_typed typed'.toHasType)
          obtain ⟨sep', bnd'⟩ := MixedProofs.Shape.cfreshEnv_separated s sep bnd
          obtain ⟨tsep', tbnd'⟩ := fresh_shape s tsep tbnd
          have hsz := size_nextB k p arg next s
          have h2 : (BTree.leaf dob' : BT (s.extend Γ).2 A).size = 1 := rfl
          have ihs := ih (.leaf dob') (next s) (by omega) (indiff_open s typed' dob' hbody)
            (goodB_of_tleaves _ (gU s)) (atomic_extend s hΓ) _ sep' tsep' _ bnd' tbnd' π
            (hπ' _ s) trivial (avoid_monoB _ (known_fresh s ρ N π hπ) (aU s))
            (fun δ hc => by
              change Tagged.outcomes (trun δ dob' _) ⊆ _
              rw [trun_open δ s typed' dob' ρ N, ← trun_body_shape δ next ρ N s]
              exact request_cancel_reply δ k qf p arg typed' _ ρ (incl δ hc) _)
          exact ihs.trans (Refinement.equiv
            (open_built (fun s => (next s).term) (fun s => (next s).termDer.toHasType) s).symm)
        · obtain ⟨e', rfl⟩ := PreProdProofs.oeval_ok hy
          exact absurd huv (of_mul_ne_one₇ e' vv)
  | req k p v next =>
    have tag : (Except.error ⟨(TSig.eprim k p : Σ'), v.eval ρ⟩,
        (1 : FreeMonoid (CEvent α Σ'))) ∈
        Tagged.outcomes (trun (fun c => (π c).getD false) (BTree.req k p v next).termDer ρ) := by
      change _ ∈ Tagged.outcomes (trun _ (.let₁ (.op (f := (TSig.eprim k p : Σ')) v.derivation)
        (elimDer (trg k) (Γ.snoc (trg k)) 0 rfl
          (fun s => (next s).termDer.rename (BTree.contRen s)))) ρ)
      rw [trun_requestF, Tagged.mem_bind]
      exact .inl ⟨_, rfl, mem_oeval.mpr ⟨p, le_rfl, mem_pending.mpr (.inl ⟨rfl, rfl⟩)⟩⟩
    cases U with
    | test x hx L R =>
      exact split x hx aU.1 (fun b => by
        have := size_prune_testB x hx L R b
        have := size_pruneB (BTree.req k p v next : BT Γ A) x b
        omega)
    | leaf e =>
      -- A generic request against an opaque leaf: expose the leaf's head.
      have hd : Indiff e := gU
      obtain ⟨u, ph, hu⟩ := leaf_head hΓ e
      have hdu := indiff_congr e ph.typing hu hd
      have runs : ∀ δ, Tagged.outcomes (trun δ e ρ) = Tagged.outcomes (trun δ ph.typing ρ) :=
        fun δ => by rw [trun_of_abortEquiv δ e ph.typing (abortEquiv_mono hu) ρ]
      have tagT : (Except.error ⟨(TSig.eprim k p : Σ'), v.eval ρ⟩,
          (1 : FreeMonoid (CEvent α Σ'))) ∈ Tagged.outcomes (PreProd.ocrun ph.typing ρ) := by
        rw [← hdu (fun c => (π c).getD false) ρ, ← runs]
        exact h _ δ0 tag
      cases ph with
      | ret w =>
        exfalso
        rw [PHead.typing, PreProdProofs.ocrun_free] at tagT
        cases (mem_pure.mp tagT).1
      | @request _ _ _ f hf arg body' typed' next'' heads replay =>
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
            indiff_congr e _ hu hd
          have hbody := indiff_bodyF k qf arg typed' hd'
          have incl : ∀ δ, Cons π δ → Tagged.outcomes
              (trun δ (.let₁ (.op (f := (TSig.eprim k p : Σ')) arg.derivation)
                (elimDer (trg k) (Γ.snoc (trg k)) 0 rfl
                  (fun s => (next s).termDer.rename (BTree.contRen s)))) ρ) ⊆
              Tagged.outcomes
                (trun δ (.let₁ (.op (f := (TSig.eprim k qf : Σ')) arg.derivation) typed') ρ) :=
            fun δ hc => by
              rw [← trun_of_abortEquiv δ e _ (abortEquiv_mono hu) ρ]
              exact h δ hc
          refine (request_reassemble k hp'' arg (body_hasType next) typed'.toHasType
            (fun s => ?_)).trans (refine_of_false (AbortEquiv.symm hu))
          obtain ⟨dob'⟩ := Derivation.ofHasType (s.open_typed typed'.toHasType)
          obtain ⟨sep', bnd'⟩ := MixedProofs.Shape.cfreshEnv_separated s sep bnd
          obtain ⟨tsep', tbnd'⟩ := fresh_shape s tsep tbnd
          have hsz := size_nextB k p arg next s
          have h2 : (BTree.leaf dob' : BT (s.extend Γ).2 A).size = 1 := rfl
          have h1 : (BTree.leaf e : BT Γ A).size = 1 := rfl
          have ihs := ih (next s) (.leaf dob') (by omega) (goodB_of_tleaves _ (gT s))
            (indiff_open s typed' dob' hbody) (atomic_extend s hΓ) _ sep' tsep' _ bnd' tbnd' π
            (hπ' _ s) (avoid_monoB _ (known_fresh s ρ N π hπ) (aT s)) trivial
            (fun δ hc => by
              change _ ⊆ Tagged.outcomes (trun δ dob' _)
              rw [trun_open δ s typed' dob' ρ N, ← trun_body_shape δ next ρ N s]
              exact request_cancel_reply δ k p qf arg _ typed' ρ (incl δ hc) _)
          exact (Refinement.equiv
            (open_built (fun s => (next s).term) (fun s => (next s).termDer.toHasType) s)).trans ihs
        · obtain ⟨e', rfl⟩ := PreProdProofs.oeval_ok hy
          exact absurd huv (of_mul_ne_one₇ e' vv)
    | req k' p' v' next' =>
      have hm := h _ δ0 tag
      change _ ∈ Tagged.outcomes (trun _ (.let₁ (.op (f := (TSig.eprim k' p' : Σ')) v'.derivation)
        (elimDer (trg k') (Γ.snoc (trg k')) 0 rfl
          (fun s => (next' s).termDer.rename (BTree.contRen s)))) ρ) at hm
      rw [trun_requestF] at hm
      have hk := tag_key hm
      subst hk
      obtain ⟨hpp, hcode⟩ := tag_same hm
      have hvv := MixedProofs.eval_injective_of (pe := false) sep bnd hcode
      subst hvv
      have each : ∀ s, Refinement TEff.pure Γ₀ Qd (s.extend Γ).2 (next s).term (next' s).term A :=
        fun s => by
          obtain ⟨sep', bnd'⟩ := MixedProofs.Shape.cfreshEnv_separated s sep bnd
          obtain ⟨tsep', tbnd'⟩ := fresh_shape s tsep tbnd
          have hsz := size_nextB k p v next s
          have hsz' := size_nextB k p' v next' s
          exact ih (next s) (next' s) (by omega) (goodB_of_tleaves _ (gT s))
            (goodB_of_tleaves _ (gU s)) (atomic_extend s hΓ) _ sep' tsep' _ bnd' tbnd' π
            (hπ' _ s) (avoid_monoB _ (known_fresh s ρ N π hπ) (aT s))
            (avoid_monoB _ (known_fresh s ρ N π hπ) (aU s))
            (fun δ hc => by
              rw [← trun_body_shape δ next ρ N s, ← trun_body_shape δ next' ρ N s]
              exact request_cancel_reply δ k p p' v _ _ ρ (h δ hc) _)
      have hv : HasType Σ' Γ₀ Γ v.term (src k) := v.derivation.toHasType
      have hp := HasType.op (Φ := Σ') (Γ := Γ₀) (f := (TSig.eprim k p : Σ')) hv
      have hq := HasType.op (Φ := Σ') (Γ := Γ₀) (f := (TSig.eprim k p' : Σ')) hv
      exact (Refinement.let₁ (Refinement.refl hp) (elimAt_refine (trg k) _ 0 rfl (fun s =>
          PreProdProofs.refine_rename_at test_renameStable (each s) (BTree.contRen s)))).trans
        (Refinement.let₁ (.primitive (Or.inl ⟨k, p, p', v.term, hpp, rfl, rfl⟩) hp hq)
          (Refinement.refl (body_hasType next')))

/-- **Readback of independent trees with opaque test-free leaves** at the
canonical input codes. -/
theorem btree_refine {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} (hΓ : Atomic Γ) (T U : BT Γ A)
    (hT : T.TLeaves) (hU : U.TLeaves)
    (h : ∀ δ : Code Σ' → Bool, Tagged.outcomes (trun δ T.termDer (codeEnv hΓ)) ⊆
      Tagged.outcomes (trun δ U.termDer (codeEnv hΓ))) :
    Refinement TEff.pure Γ₀ Qd Γ T.term U.term A :=
  bread (T.size + U.size) T U le_rfl (goodB_of_tleaves T hT) (goodB_of_tleaves U hU) hΓ
    (codeEnv hΓ) (MixedProofs.codeEnv_separated hΓ) (tsep_codeEnv hΓ) n
    (MixedProofs.codeEnv_bounded hΓ) (tbnd_codeEnv hΓ) (fun _ => none) (fun _ _ e => by cases e)
    (avoid_monoB T (fun i hk => by obtain ⟨_, hs⟩ := hk; simp at hs) (avoid_falseB T))
    (avoid_monoB U (fun i hk => by obtain ⟨_, hs⟩ := hk; simp at hs) (avoid_falseB U))
    (fun δ _ => h δ)

end Main

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestProofs
