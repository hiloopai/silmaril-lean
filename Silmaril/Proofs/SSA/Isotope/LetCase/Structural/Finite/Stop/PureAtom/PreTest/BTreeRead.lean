module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.BTree.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.HTreeRead

/-! # Proofs: request bodies built from their shapes, and pruning through them

- `elimAt_rename`, `replTest_elimAt`: renaming and test replacement commute with
  the shape elimination, acting on each shape's continuation;
- `elimAt_equiv`, `elimAt_refine`: the elimination is a congruence in its
  per-shape continuations;
- `elimRen_weaken`, `elimWk_val`, `elimRen_fresh_le`, `elimLift_fix`: where the
  older slots and the fresh atoms of a shape sit inside its elimination;
- `prune_knownB`: **pruning a known test through requests**: replacing every
  test of `x` by its known answer, in a renamed tree term, is derivably the term
  of the pruned tree. At a request the replacement passes through the built body
  into each reply continuation, at `x`'s weakened slot.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestProofs

open LocallyNameless (AbortEquiv Derivation Equiv HasType Pure Refinement Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open PreProd (PrSig PTy)
open PreProdProofs (mem_oeval)
open MixedProofs (CSeparated CBounded mem_pending mem_pure)
open PreTest

set_option backward.isDefEq.respectTransparency false

variable {α : Type} {K : Type} {G : Type} {gsrc : G → Ty α} {gtrg : G → PTy α} {P : K → Type}
  {src trg : K → Ty α} {a₀ : α}

local notation "Σ'" => TSig G gsrc gtrg K P src trg a₀
local notation "BT" => BTree G gsrc gtrg K P src trg a₀

/-! ## Shape eliminations -/

theorem elimLift_wk {R : Ty α} (s : Shape R) : ∀ {m m' : Nat} {Δ : BoundCtx (Ty α) m}
    {Δ' : BoundCtx (Ty α) m'} (g : BoundCtx.Renaming Δ Δ') (j : Fin m),
    (s.elimLift g).toFun ((s.elimWk Δ).toFun j) = (s.elimWk Δ').toFun (g.toFun j) := by
  induction s with
  | atom => intro _ _ _ _ _ _; rfl
  | unit => intro _ _ _ _ _ _; rfl
  | inl s ih => intro _ _ _ _ g j; exact ih _ j.succ
  | inr s ih => intro _ _ _ _ g j; exact ih _ j.succ
  | pair s₁ s₂ ih₁ ih₂ =>
    intro _ _ _ _ g j
    exact (ih₁ _ _).trans (congrArg _ (ih₂ _ j.succ.succ))

theorem elimAt_rename : ∀ (X : Ty α) {m m' : Nat} {Δ : BoundCtx (Ty α) m}
    {Δ' : BoundCtx (Ty α) m'} (f : BoundCtx.Renaming Δ Δ') (i : Fin m)
    (k : (s : Shape X) → Tm Empty Σ' (s.elimCtx Δ).1),
    (elimAt X Δ i k).rename f.toFun =
      elimAt X Δ' (f.toFun i) (fun s => (k s).rename (s.elimLift f).toFun)
  | .base _, _, _, _, _, _, _, _ => rfl
  | .unit, _, _, _, _, _, _, _ => rfl
  | .empty, _, _, _, _, _, _, _ => rfl
  | .coprod A B, _, _, Δ, Δ', f, i, k => by
    change Tm.case (.bv (f.toFun i)) ((elimAt A (Δ.snoc A) 0 _).rename (f.up A).toFun)
      ((elimAt B (Δ.snoc B) 0 _).rename (f.up B).toFun) = _
    rw [elimAt_rename A (f.up A), elimAt_rename B (f.up B)]
    rfl
  | .product A B, _, _, Δ, Δ', f, i, k => by
    change Tm.let₂ (.bv (f.toFun i))
      ((elimAt B ((Δ.snoc A).snoc B) 0 _).rename ((f.up A).up B).toFun) = _
    rw [elimAt_rename B ((f.up A).up B)]
    change Tm.let₂ (.bv (f.toFun i)) (elimAt B ((Δ'.snoc A).snoc B) 0 _) =
      Tm.let₂ (.bv (f.toFun i)) (elimAt B ((Δ'.snoc A).snoc B) 0 _)
    congr 2
    funext s₂
    rw [elimAt_rename A, elimLift_wk s₂ ((f.up A).up B) 1]
    rfl

/-- The binder depth reached inside a shape's elimination. -/
@[expose] def kAlong : {R : Ty α} → Shape R → Nat → Nat
  | _, .atom _, kk => kk
  | _, .unit, kk => kk
  | _, .inl s, kk => kAlong s (kk + 1)
  | _, .inr s, kk => kAlong s (kk + 1)
  | _, .pair s₁ s₂, kk => kAlong s₁ (kAlong s₂ (kk + 2))

/-- A term lifted through a shape's elimination binders. -/
@[expose] def rAlong : {R : Ty α} → (s : Shape R) → {m : Nat} → (Δ : BoundCtx (Ty α) m) →
    Tm Empty Σ' m → Tm Empty Σ' (s.elimCtx Δ).1
  | _, .atom _, _, _, t => t
  | _, .unit, _, _, t => t
  | _, @Shape.inl _ A _ s, _, Δ, t => rAlong s (Δ.snoc A) t.lift
  | _, @Shape.inr _ _ B s, _, Δ, t => rAlong s (Δ.snoc B) t.lift
  | _, @Shape.pair _ A B s₁ s₂, _, Δ, t =>
    rAlong s₁ (s₂.elimCtx ((Δ.snoc A).snoc B)).2 (rAlong s₂ ((Δ.snoc A).snoc B) t.lift.lift)

theorem replTest_elimAt (ix : Nat) : ∀ (X : Ty α) {m : Nat} (Δ : BoundCtx (Ty α) m) (i : Fin m)
    (kk : Nat) (R : Tm Empty Σ' m) (k : (s : Shape X) → Tm Empty Σ' (s.elimCtx Δ).1),
    replTest ix kk R (elimAt X Δ i k) =
      elimAt X Δ i (fun s => replTest ix (kAlong s kk) (rAlong s Δ R) (k s))
  | .base _, _, _, _, _, _, _ => rfl
  | .unit, _, _, _, _, _, _ => rfl
  | .empty, _, _, _, _, _, _ => rfl
  | .coprod A B, _, Δ, i, kk, R, k => by
    change Tm.case (.bv i) (replTest ix (kk + 1) R.lift (elimAt A (Δ.snoc A) 0 _))
      (replTest ix (kk + 1) R.lift (elimAt B (Δ.snoc B) 0 _)) = _
    rw [replTest_elimAt ix A, replTest_elimAt ix B]
    rfl
  | .product A B, _, Δ, i, kk, R, k => by
    change Tm.let₂ (.bv i) (replTest ix (kk + 2) R.lift.lift (elimAt B ((Δ.snoc A).snoc B) 0 _)) = _
    rw [replTest_elimAt ix B]
    change Tm.let₂ (.bv i) (elimAt B ((Δ.snoc A).snoc B) 0 _) =
      Tm.let₂ (.bv i) (elimAt B ((Δ.snoc A).snoc B) 0 _)
    congr 2
    funext s₂
    rw [replTest_elimAt ix A]
    rfl

theorem kAlong_eq {R : Ty α} (s : Shape R) : ∀ kk, kAlong s kk = kk + s.depth := by
  induction s with
  | atom => intro kk; rfl
  | unit => intro kk; rfl
  | inl s ih => intro kk; simp only [kAlong, Shape.depth, ih]; omega
  | inr s ih => intro kk; simp only [kAlong, Shape.depth, ih]; omega
  | pair s₁ s₂ ih₁ ih₂ => intro kk; simp only [kAlong, Shape.depth, ih₁, ih₂]; omega

theorem rAlong_injB {R : Ty α} (s : Shape R) : ∀ {m : Nat} (Δ : BoundCtx (Ty α) m) (b : Bool)
    (j : Fin m), rAlong s Δ (injB b (.bv j) : Tm Empty Σ' m) = injB b (.bv ((s.elimWk Δ).toFun j)) := by
  induction s with
  | atom => intro _ _ _ _; rfl
  | unit => intro _ _ _ _; rfl
  | inl s ih =>
    intro _ Δ b j
    change rAlong s _ (injB b (Tm.bv j)).lift = _
    rw [injB_lift]
    exact ih _ b j.succ
  | inr s ih =>
    intro _ Δ b j
    change rAlong s _ (injB b (Tm.bv j)).lift = _
    rw [injB_lift]
    exact ih _ b j.succ
  | pair s₁ s₂ ih₁ ih₂ =>
    intro _ Δ b j
    change rAlong s₁ _ (rAlong s₂ _ (injB b (Tm.bv j)).lift.lift) = _
    rw [injB_lift, injB_lift]
    change rAlong s₁ _ (rAlong s₂ _ (injB b (Tm.bv j.succ.succ))) = _
    rw [ih₂, ih₁]
    rfl

theorem elimAt_equiv {A : Ty α} : ∀ (X : Ty α) {m : Nat} (Δ : BoundCtx (Ty α) m) (i : Fin m),
    Δ.get i = X → ∀ {k k' : (s : Shape X) → Tm Empty Σ' (s.elimCtx Δ).1},
    (∀ s, Equiv TEff.pure Γ₀ (s.elimCtx Δ).2 (k s) (k' s) A) →
    Equiv TEff.pure Γ₀ Δ (elimAt X Δ i k) (elimAt X Δ i k') A
  | .base a, _, _, _, _, _, _, h => h (.atom a)
  | .unit, _, _, _, _, _, _, h => h .unit
  | .empty, _, _, i, hi, _, _, _ => .refl (.abort (varDerivation i hi).toHasType)
  | .coprod X Y, _, Δ, i, hi, _, _, h =>
    Equiv.case (.refl (varDerivation i hi).toHasType)
      (elimAt_equiv X (Δ.snoc X) 0 rfl (fun s => h (.inl s)))
      (elimAt_equiv Y (Δ.snoc Y) 0 rfl (fun s => h (.inr s)))
  | .product X Y, _, Δ, i, hi, _, _, h =>
    Equiv.let₂ (.refl (varDerivation i hi).toHasType)
      (elimAt_equiv Y ((Δ.snoc X).snoc Y) 0 rfl (fun s₂ =>
        elimAt_equiv X _ (pairFst s₂ Δ) (pairFst_typed s₂ Δ) (fun s₁ => h (.pair s₁ s₂))))

/-! ## Where the slots sit -/

theorem elimRen_weaken {R : Ty α} (s : Shape R) : ∀ {n m : Nat} {Γ' : BoundCtx (Ty α) n}
    {Δ : BoundCtx (Ty α) m} (r : BoundCtx.Renaming Γ' Δ) (i : Fin m) (hi : Δ.get i = R)
    (j : Fin n), (s.elimRen r i hi).toFun ((s.weaken Γ').toFun j) = (s.elimWk Δ).toFun (r.toFun j) := by
  induction s with
  | atom => intro _ _ _ _ _ _ _ _; rfl
  | unit => intro _ _ _ _ _ _ _ _; rfl
  | @inl A B s ih =>
    intro _ _ _ Δ r _ _ j; exact ih (Δ := Δ.snoc A) (r.comp (BoundCtx.Renaming.succ Δ A)) 0 rfl j
  | @inr A B s ih =>
    intro _ _ _ Δ r _ _ j; exact ih (Δ := Δ.snoc B) (r.comp (BoundCtx.Renaming.succ Δ B)) 0 rfl j
  | @pair A B s₁ s₂ ih₁ ih₂ =>
    intro _ _ _ Δ r _ _ j
    exact (ih₁ _ _ _ _).trans (congrArg _ (ih₂ (Δ := (Δ.snoc A).snoc B)
      ((r.comp (BoundCtx.Renaming.succ Δ A)).comp (BoundCtx.Renaming.succ (Δ.snoc A) B)) 0 rfl j))

theorem elimWk_val {R : Ty α} (s : Shape R) : ∀ {m : Nat} (Δ : BoundCtx (Ty α) m) (j : Fin m),
    ((s.elimWk Δ).toFun j).val = j.val + s.depth := by
  induction s with
  | atom => intro _ _ _; rfl
  | unit => intro _ _ _; rfl
  | @inl A B s ih =>
    intro _ Δ j
    have := ih (Δ.snoc A) j.succ
    simp only [Fin.val_succ] at this
    change ((s.elimWk _).toFun j.succ).val = _
    simp only [Shape.depth]
    omega
  | @inr A B s ih =>
    intro _ Δ j
    have := ih (Δ.snoc B) j.succ
    simp only [Fin.val_succ] at this
    change ((s.elimWk _).toFun j.succ).val = _
    simp only [Shape.depth]
    omega
  | @pair A B s₁ s₂ ih₁ ih₂ =>
    intro _ Δ j
    have h₂ := ih₂ ((Δ.snoc A).snoc B) j.succ.succ
    have h₁ := ih₁ (s₂.elimCtx ((Δ.snoc A).snoc B)).2 ((s₂.elimWk ((Δ.snoc A).snoc B)).toFun j.succ.succ)
    simp only [Fin.val_succ] at h₂
    change ((s₁.elimWk _).toFun ((s₂.elimWk _).toFun j.succ.succ)).val = _
    simp only [Shape.depth]
    omega

theorem elimWk_inj {R : Ty α} (s : Shape R) {m : Nat} (Δ : BoundCtx (Ty α) m) {j j' : Fin m}
    (h : (s.elimWk Δ).toFun j = (s.elimWk Δ).toFun j') : j = j' := by
  have := congrArg Fin.val h
  rw [elimWk_val, elimWk_val] at this
  exact Fin.ext (by omega)

theorem elimRen_fresh_le {R : Ty α} (s : Shape R) : ∀ {n m : Nat} {Γ' : BoundCtx (Ty α) n}
    {Δ : BoundCtx (Ty α) m} (r : BoundCtx.Renaming Γ' Δ) (i : Fin m) (hi : Δ.get i = R)
    (j : Fin (s.extend Γ').1), (∀ j₀, (s.weaken Γ').toFun j₀ ≠ j) →
    ((s.elimRen r i hi).toFun j).val ≤ i.val + s.depth := by
  induction s with
  | atom =>
    intro _ _ _ _ r i hi j hj
    cases j using Fin.cases with
    | zero => exact Nat.le_add_right _ _
    | succ j₀ => exact absurd rfl (hj j₀)
  | unit => intro _ _ _ _ r i hi j hj; exact absurd rfl (hj j)
  | @inl A B s ih =>
    intro _ _ _ Δ r i hi j hj
    have := ih (Δ := Δ.snoc A) (r.comp (BoundCtx.Renaming.succ Δ A)) 0 rfl j hj
    change _ ≤ 0 + s.depth at this
    change ((s.elimRen (r.comp (BoundCtx.Renaming.succ Δ A)) 0 rfl).toFun j).val ≤ i.val + (s.depth + 1)
    omega
  | @inr A B s ih =>
    intro _ _ _ Δ r i hi j hj
    have := ih (Δ := Δ.snoc B) (r.comp (BoundCtx.Renaming.succ Δ B)) 0 rfl j hj
    change _ ≤ 0 + s.depth at this
    change ((s.elimRen (r.comp (BoundCtx.Renaming.succ Δ B)) 0 rfl).toFun j).val ≤ i.val + (s.depth + 1)
    omega
  | @pair A B s₁ s₂ ih₁ ih₂ =>
    intro _ _ Γ' Δ r i hi j hj
    simp only [Shape.depth]
    by_cases hw : ∃ j', (s₁.weaken _).toFun j' = j
    · obtain ⟨j', rfl⟩ := hw
      have hj' : ∀ j₀, (s₂.weaken Γ').toFun j₀ ≠ j' := fun j₀ e => hj j₀ (by
        change (s₁.weaken _).toFun ((s₂.weaken Γ').toFun j₀) = _
        rw [e])
      change ((s₁.elimRen _ _ _).toFun ((s₁.weaken _).toFun j')).val ≤ _
      rw [elimRen_weaken, elimWk_val]
      have := ih₂ (Δ := (Δ.snoc A).snoc B)
        ((r.comp (BoundCtx.Renaming.succ Δ A)).comp (BoundCtx.Renaming.succ (Δ.snoc A) B)) 0 rfl j' hj'
      change _ ≤ 0 + s₂.depth at this
      omega
    · have := ih₁ (s₂.elimRen ((r.comp (BoundCtx.Renaming.succ Δ A)).comp
        (BoundCtx.Renaming.succ (Δ.snoc A) B)) 0 rfl) (pairFst s₂ Δ) (pairFst_typed s₂ Δ) j
        (fun j₀ e => hw ⟨j₀, e⟩)
      have hp : (pairFst (A := A) s₂ Δ).val = 1 + s₂.depth := elimWk_val s₂ _ 1
      change _ ≤ (pairFst (A := A) s₂ Δ).val + s₁.depth at this
      change ((s₁.elimRen (s₂.elimRen ((r.comp (BoundCtx.Renaming.succ Δ A)).comp
        (BoundCtx.Renaming.succ (Δ.snoc A) B)) 0 rfl) (pairFst s₂ Δ)
        (pairFst_typed s₂ Δ)).toFun j).val ≤ i.val + (s₁.depth + (s₂.depth + 2))
      omega

theorem elimLift_fix {R : Ty α} (s : Shape R) : ∀ {m m' : Nat} {Δ : BoundCtx (Ty α) m}
    {Δ' : BoundCtx (Ty α) m'} (g : BoundCtx.Renaming Δ Δ') (c : Nat),
    (∀ j : Fin m, j.val < c → (g.toFun j).val = j.val) →
    ∀ j : Fin (s.elimCtx Δ).1, j.val < s.depth + c → ((s.elimLift g).toFun j).val = j.val := by
  have upfix : ∀ {m m' : Nat} {Δ : BoundCtx (Ty α) m} {Δ' : BoundCtx (Ty α) m'}
      (g : BoundCtx.Renaming Δ Δ') (c : Nat) (X : Ty α),
      (∀ j : Fin m, j.val < c → (g.toFun j).val = j.val) →
      ∀ j : Fin (m + 1), j.val < c + 1 → ((g.up X).toFun j).val = j.val := by
    intro _ _ _ _ g c X hg j hj
    cases j using Fin.cases with
    | zero => rfl
    | succ j₀ =>
      change (g.toFun j₀).succ.val = j₀.succ.val
      simp only [Fin.val_succ] at hj ⊢
      rw [hg j₀ (by omega)]
  induction s with
  | atom => intro _ _ _ _ g c hg j hj; exact hg j (by simpa [Shape.depth] using hj)
  | unit => intro _ _ _ _ g c hg j hj; exact hg j (by simpa [Shape.depth] using hj)
  | inl s ih =>
    intro _ _ _ _ g c hg j hj
    exact ih _ (c + 1) (upfix g c _ hg) j (by simp only [Shape.depth] at hj; omega)
  | inr s ih =>
    intro _ _ _ _ g c hg j hj
    exact ih _ (c + 1) (upfix g c _ hg) j (by simp only [Shape.depth] at hj; omega)
  | pair s₁ s₂ ih₁ ih₂ =>
    intro _ _ _ _ g c hg j hj
    refine ih₁ _ (s₂.depth + (c + 2)) (ih₂ _ (c + 2) ?_) j (by simp only [Shape.depth] at hj; omega)
    intro j' hj'
    exact upfix _ (c + 1) _ (upfix g c _ hg) j' hj'

/-! ## Pruning through requests -/

/-- **Pruning a known test through requests**, generalized over the renaming. -/
theorem prune_knownB : {n : Nat} → {Γ : BoundCtx (Ty α) n} → {A : Ty α} → (L : BT Γ A) →
    L.TLeaves → {n' : Nat} → {Γ' : BoundCtx (Ty α) n'} →
    (w : BoundCtx.Renaming Γ Γ') → (x : Fin n) → (∀ i, w.toFun i = w.toFun x → i = x) →
    (b : Bool) → (j : Fin n') → Γ'.get j = .unit → (ix k : Nat) → (w.toFun x).val = k + ix →
    Equiv TEff.pure Γ₀ Γ' (replTest ix k (injB b (.bv j)) (L.term.rename w.toFun))
      ((L.pruneSlot x b).term.rename w.toFun) A
  | _, _, _, .leaf d, hT, _, _, w, _, _, _, _, _, _, _, _ => by
    rw [replTest_tfree _ _ _ _ (tfree_rename (BTree.leaf (G := G) (gsrc := gsrc) (gtrg := gtrg)
      (K := K) (P := P) (src := src) (trg := trg) (a₀ := a₀) d).term _ hT)]
    exact .refl ((BTree.leaf (G := G) (gsrc := gsrc) (gtrg := gtrg) (K := K) (P := P) (src := src)
      (trg := trg) (a₀ := a₀) d).termDer.toHasType.rename w)
  | _, Γ, _, .test i hi L R, hT, _, Γ', w, x, hinj, b, j, hj, ix, k, hk => by
    let w₁ : BoundCtx.Renaming Γ (Γ'.snoc .unit) := w.comp (BoundCtx.Renaming.succ Γ' .unit)
    have hinj₁ : ∀ i, w₁.toFun i = w₁.toFun x → i = x := fun i e => hinj i (Fin.succ_inj.mp e)
    have hj₁ : (Γ'.snoc .unit).get j.succ = .unit := hj
    have hk₁ : (w₁.toFun x).val = (k + 1) + ix := by
      change (w.toFun x).succ.val = _
      simp only [Fin.val_succ]
      omega
    have ihL := prune_knownB L hT.1 w₁ x hinj₁ b j.succ hj₁ ix (k + 1) hk₁
    have ihR := prune_knownB R hT.2 w₁ x hinj₁ b j.succ hj₁ ix (k + 1) hk₁
    have eb : (injB b (Tm.bv j : Tm Empty Σ' _)).lift = injB b (.bv j.succ) := by cases b <;> rfl
    rw [← eb] at ihL ihR
    have eL : (L.term.lift).rename (Tm.up w.toFun) = L.term.rename w₁.toFun :=
      lift_rename_up _ _
    have eR : (R.term.lift).rename (Tm.up w.toFun) = R.term.rename w₁.toFun :=
      lift_rename_up _ _
    by_cases e : i = x
    · subst e
      have hjb : HasType Σ' Γ₀ Γ' (.bv j) .unit := hj ▸ .bv
      change Equiv _ _ _ (Tm.case (if (w.toFun i).val = k + ix then _ else _)
        (replTest ix (k + 1) (injB b (.bv j)).lift ((L.term.lift).rename (Tm.up w.toFun)))
        (replTest ix (k + 1) (injB b (.bv j)).lift ((R.term.lift).rename (Tm.up w.toFun))))
        (((BTree.test i hi L R).pruneSlot i b).term |>.rename w.toFun) _
      rw [ite_eq_left_of_eq_true _ _ (eq_true hk), eL, eR]
      have hpL := ihL.hasType
      have hpR := ihR.hasType
      cases b with
      | true =>
        have hp : (BTree.test i hi L R).pruneSlot i true = L.pruneSlot i true := by
          simp [BTree.pruneSlot]
        rw [hp]
        change Equiv _ _ _ (Tm.case (.inl (.bv j)) _ _) ((L.pruneSlot i true).term.rename w.toFun) _
        have beta := (Equiv.caseBetaL (pureEff := TEff.pure) hjb hpL.2 hpR.1).trans
          (Equiv.letBeta .bv hjb hpL.2)
        have inst : ((L.pruneSlot i true).term.rename w₁.toFun).instantiate (.bv j) =
            (L.pruneSlot i true).term.rename w.toFun := by
          rw [show w₁.toFun = fun i => (w.toFun i).succ from rfl, ← Tm.rename_comp]
          exact PreFinProofs.lift_instantiate _ _
        rw [inst] at beta
        exact (Equiv.case (.refl (.inl hjb)) ihL (.refl hpR.1)).trans beta
      | false =>
        have hp : (BTree.test i hi L R).pruneSlot i false = R.pruneSlot i false := by
          simp [BTree.pruneSlot]
        rw [hp]
        change Equiv _ _ _ (Tm.case (.inr (.bv j)) _ _) ((R.pruneSlot i false).term.rename w.toFun) _
        have beta := (Equiv.caseBetaR (pureEff := TEff.pure) hjb hpL.1 hpR.2).trans
          (Equiv.letBeta .bv hjb hpR.2)
        have inst : ((R.pruneSlot i false).term.rename w₁.toFun).instantiate (.bv j) =
            (R.pruneSlot i false).term.rename w.toFun := by
          rw [show w₁.toFun = fun i => (w.toFun i).succ from rfl, ← Tm.rename_comp]
          exact PreFinProofs.lift_instantiate _ _
        rw [inst] at beta
        exact (Equiv.case (.refl (.inr hjb)) (.refl hpL.1) ihR).trans beta
    · have ne : ¬ (w.toFun i).val = k + ix := fun h' => e (hinj i (Fin.ext (h'.trans hk.symm)))
      change Equiv _ _ _ (Tm.case (if (w.toFun i).val = k + ix then _ else _)
        (replTest ix (k + 1) (injB b (.bv j)).lift ((L.term.lift).rename (Tm.up w.toFun)))
        (replTest ix (k + 1) (injB b (.bv j)).lift ((R.term.lift).rename (Tm.up w.toFun))))
        (((BTree.test i hi L R).pruneSlot x b).term |>.rename w.toFun) _
      rw [ite_eq_right_of_eq_false _ _ (eq_false ne), eL, eR]
      have hp : (BTree.test i hi L R).pruneSlot x b = .test i hi (L.pruneSlot x b) (R.pruneSlot x b) := by
        simp [BTree.pruneSlot, e]
      rw [hp]
      change Equiv _ _ _ _ (Tm.case _ (((L.pruneSlot x b).term.lift).rename (Tm.up w.toFun))
        (((R.pruneSlot x b).term.lift).rename (Tm.up w.toFun))) _
      rw [lift_rename_up, lift_rename_up]
      have ht : HasType Σ' Γ₀ Γ' (.op (TSig.test : Σ') (.bv (w.toFun i))) Bit :=
        test_typed ((w.typed i).trans hi)
      exact Equiv.case (.refl ht) ihL ihR
  | n₀, Γ, A, .req kk p v next, hT, _, Γ', w, x, hinj, b, j, hj, ix, k, hk => by
    have hvt : TFree ((v.term).rename w.toFun) := tfree_rename _ _ (free_tfree v)
    let W : (s : Shape (trg kk)) → BoundCtx.Renaming (s.extend Γ).2 (s.elimCtx (Γ'.snoc (trg kk))).2 :=
      fun s => (BTree.contRen s).comp (s.elimLift (w.up (trg kk)))
    have hW : ∀ (s : Shape (trg kk)) (i : Fin n₀),
        (W s).toFun ((s.weaken Γ).toFun i) = (s.elimWk _).toFun (w.toFun i).succ := fun s i => by
      change (s.elimLift (w.up _)).toFun ((BTree.contRen s).toFun ((s.weaken Γ).toFun i)) = _
      rw [elimRen_weaken, elimLift_wk]
      rfl
    have each : ∀ s : Shape (trg kk), Equiv TEff.pure Γ₀ (s.elimCtx (Γ'.snoc (trg kk))).2
        (replTest ix (kAlong s (k + 1)) (rAlong s _ (injB b (Tm.bv j)).lift)
          (((next s).term.rename (BTree.contRen s).toFun).rename (s.elimLift (w.up _)).toFun))
        ((((next s).pruneSlot ((s.weaken Γ).toFun x) b).term.rename (BTree.contRen s).toFun).rename
          (s.elimLift (w.up _)).toFun) A := fun s => by
      rw [injB_lift]
      change Equiv _ _ _ (replTest ix _ (rAlong s _ (injB b (Tm.bv j.succ))) _) _ _
      rw [rAlong_injB, Tm.rename_comp, Tm.rename_comp]
      have hinj' : ∀ i', (W s).toFun i' = (W s).toFun ((s.weaken Γ).toFun x) →
          i' = (s.weaken Γ).toFun x := fun i' e => by
        by_cases hw : ∃ i₀, (s.weaken Γ).toFun i₀ = i'
        · obtain ⟨i₀, rfl⟩ := hw
          rw [hW, hW] at e
          have := Fin.succ_inj.mp (elimWk_inj s _ e)
          rw [hinj i₀ this]
        · exfalso
          have h1 := elimRen_fresh_le s (BoundCtx.Renaming.succ Γ (trg kk)) 0 rfl i'
            (fun i₀ e' => hw ⟨i₀, e'⟩)
          change ((BTree.contRen s).toFun i').val ≤ 0 + s.depth at h1
          have h2 := elimLift_fix s (w.up (trg kk)) 1 (fun j' hj' => by
            have : j' = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
            subst this; rfl) ((BTree.contRen s).toFun i') (by omega)
          have hx : ((W s).toFun ((s.weaken Γ).toFun x)).val = (w.toFun x).val + 1 + s.depth := by
            rw [hW, elimWk_val]
            simp only [Fin.val_succ]
          have hi' : ((W s).toFun i').val = ((BTree.contRen s).toFun i').val := h2
          have h3 := congrArg Fin.val e
          omega
      have hk' : ((W s).toFun ((s.weaken Γ).toFun x)).val = kAlong s (k + 1) + ix := by
        rw [hW, elimWk_val, kAlong_eq]
        simp only [Fin.val_succ]
        omega
      exact prune_knownB (next s) (hT s) (W s) ((s.weaken Γ).toFun x) hinj' b _
        (((s.elimWk _).typed j.succ).trans hj) ix (kAlong s (k + 1)) hk'
    change Equiv _ _ _ (Tm.let₁ (Tm.op _ (replTest ix k (injB b (.bv j)) ((v.term).rename w.toFun)))
      (replTest ix (k + 1) (injB b (.bv j)).lift
        ((elimAt (trg kk) (Γ.snoc (trg kk)) 0 _).rename (Tm.up w.toFun))))
      (Tm.let₁ _ ((elimAt (trg kk) (Γ.snoc (trg kk)) 0 _).rename (Tm.up w.toFun))) _
    rw [replTest_tfree _ _ _ _ hvt]
    change Equiv _ _ _ (Tm.let₁ _ (replTest ix (k + 1) (injB b (.bv j)).lift
        ((elimAt (trg kk) (Γ.snoc (trg kk)) 0 _).rename (w.up (trg kk)).toFun)))
      (Tm.let₁ _ ((elimAt (trg kk) (Γ.snoc (trg kk)) 0 _).rename (w.up (trg kk)).toFun)) _
    rw [elimAt_rename, elimAt_rename, replTest_elimAt]
    have hv : HasType Σ' Γ₀ Γ' ((v.term).rename w.toFun) (src kk) := v.derivation.toHasType.rename w
    exact .let₁ (.refl (.op (f := (TSig.eprim kk p : Σ')) hv))
      (elimAt_equiv (trg kk) _ 0 rfl each)

/-- **Pruning both branches of a test**, derivably, through requests. -/
theorem test_pruneB {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} (x : Fin n)
    (hx : Γ.get x = .base a₀) (L R : BT Γ A) (hTL : L.TLeaves) (hTR : R.TLeaves) :
    Equiv TEff.pure Γ₀ Γ (BTree.test x hx L R).term
      (BTree.test x hx (L.pruneSlot x true) (R.pruneSlot x false)).term A := by
  have known := branch_known x hx (L.termDer.lift (B := .unit)).toHasType
    (R.termDer.lift (B := .unit)).toHasType
  have kL := prune_knownB L hTL (BoundCtx.Renaming.succ Γ .unit) x
    (fun i e => Fin.succ_inj.mp e) true 0 rfl x.val 1 (by change x.val + 1 = 1 + x.val; omega)
  have kR := prune_knownB R hTR (BoundCtx.Renaming.succ Γ .unit) x
    (fun i e => Fin.succ_inj.mp e) false 0 rfl x.val 1 (by change x.val + 1 = 1 + x.val; omega)
  have ht : HasType Σ' Γ₀ Γ (.op (TSig.test : Σ') (.bv x)) Bit := test_typed hx
  exact known.trans (Equiv.case (.refl ht) kL kR)

/-! ## Splitting, runs and bookkeeping -/

theorem split_equivB {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} (x : Fin n)
    (hx : Γ.get x = .base a₀) (T : BT Γ A) (hT : T.TLeaves) :
    Equiv TEff.pure Γ₀ Γ T.term
      (BTree.test x hx (T.pruneSlot x true) (T.pruneSlot x false)).term A :=
  (case_insert x hx T.termDer.toHasType).trans (test_pruneB x hx T T hT hT)

theorem tleaves_pruneB : {n : Nat} → {Γ : BoundCtx (Ty α) n} → {A : Ty α} → (T : BT Γ A) →
    (x : Fin n) → (b : Bool) → T.TLeaves → (T.pruneSlot x b).TLeaves
  | _, _, _, .leaf _, _, _, h => h
  | _, _, _, .test i hi L R, x, b, h => by
    by_cases e : i = x
    · cases b
      · simpa [BTree.pruneSlot, e] using tleaves_pruneB R x false h.2
      · simpa [BTree.pruneSlot, e] using tleaves_pruneB L x true h.1
    · simp only [BTree.pruneSlot, e, ite_false]
      exact ⟨tleaves_pruneB L x b h.1, tleaves_pruneB R x b h.2⟩
  | _, Γ, _, .req _ _ _ next, x, b, h => fun s => tleaves_pruneB (next s) ((s.weaken Γ).toFun x) b (h s)

private theorem le_sum_mapB {β : Type} {f : β → Nat} : {l : List β} → {x : β} → x ∈ l →
    f x ≤ (l.map f).sum
  | a :: l, x, h => by
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := le_sum_mapB (f := f) h
      omega

private theorem sum_map_le {β : Type} {f g : β → Nat} (h : ∀ x, f x ≤ g x) :
    (l : List β) → (l.map f).sum ≤ (l.map g).sum
  | [] => le_rfl
  | a :: l => by
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
    have := sum_map_le h l
    have := h a
    omega

theorem size_posB : {n : Nat} → {Γ : BoundCtx (Ty α) n} → {A : Ty α} → (T : BT Γ A) → 1 ≤ T.size
  | _, _, _, .leaf _ => le_rfl
  | _, _, _, .test _ _ _ _ => Nat.le_add_left _ _
  | _, _, _, .req _ _ _ _ => Nat.le_add_left _ _

theorem size_nextB {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} (k : K) (p : P k)
    (v : Free Σ' false Γ (src k)) (next : (s : Shape (trg k)) → BT (s.extend Γ).2 A)
    (s : Shape (trg k)) : (next s).size + 1 ≤ (BTree.req k p v next).size := by
  have : (next s).size ≤ ((PreTest.Shape.all (trg k)).map (fun s => (next s).size)).sum :=
    le_sum_mapB (f := fun s => (next s).size) (Shape.mem_all s)
  change _ ≤ _ + 1
  omega

theorem size_pruneB : {n : Nat} → {Γ : BoundCtx (Ty α) n} → {A : Ty α} → (T : BT Γ A) →
    (x : Fin n) → (b : Bool) → (T.pruneSlot x b).size ≤ T.size
  | _, _, _, .leaf _, _, _ => le_rfl
  | _, _, _, .test i hi L R, x, b => by
    have hL := size_pruneB L x b
    have hR := size_pruneB R x b
    by_cases e : i = x
    · cases b <;> simp [BTree.pruneSlot, e, BTree.size] <;> omega
    · simp [BTree.pruneSlot, e, BTree.size]; omega
  | _, Γ, _, .req k p v next, x, b => by
    change ((PreTest.Shape.all (trg k)).map (fun s => ((next s).pruneSlot _ b).size)).sum + 1 ≤
      ((PreTest.Shape.all (trg k)).map (fun s => (next s).size)).sum + 1
    have := sum_map_le (fun s => size_pruneB (next s) ((s.weaken Γ).toFun x) b)
      (PreTest.Shape.all (trg k))
    omega

theorem size_prune_testB {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} (x : Fin n)
    (hx : Γ.get x = .base a₀) (L R : BT Γ A) (b : Bool) :
    ((BTree.test x hx L R).pruneSlot x b).size < (BTree.test x hx L R).size := by
  have hL := size_pruneB L x b
  have hR := size_pruneB R x b
  cases b <;> simp [BTree.pruneSlot, BTree.size] <;> omega

theorem avoid_monoB : {n : Nat} → {Γ : BoundCtx (Ty α) n} → {A : Ty α} → (T : BT Γ A) →
    {Pk Qk : Fin n → Prop} → (∀ i, Qk i → Pk i) → T.TAvoid Pk → T.TAvoid Qk
  | _, _, _, .leaf _, _, _, _, _ => trivial
  | _, _, _, .test i _ L R, _, Qk, hPQ, h =>
    show ¬ Qk i ∧ L.TAvoid Qk ∧ R.TAvoid Qk from
      ⟨fun hq => h.1 (hPQ i hq), avoid_monoB L hPQ h.2.1, avoid_monoB R hPQ h.2.2⟩
  | _, _, _, .req _ _ _ next, _, _, hPQ, h => fun s =>
    avoid_monoB (next s) (fun _ ⟨i, e, hq⟩ => ⟨i, e, hPQ i hq⟩) (h s)

theorem avoid_falseB : {n : Nat} → {Γ : BoundCtx (Ty α) n} → {A : Ty α} → (T : BT Γ A) →
    T.TAvoid (fun _ => False)
  | _, _, _, .leaf _ => trivial
  | _, _, _, .test _ _ L R =>
    show ¬ False ∧ L.TAvoid (fun _ => False) ∧ R.TAvoid (fun _ => False) from
      ⟨id, avoid_falseB L, avoid_falseB R⟩
  | _, _, _, .req _ _ _ next => fun s =>
    avoid_monoB (next s) (fun _ ⟨_, _, h⟩ => h) (avoid_falseB (next s))

theorem avoid_pruneB : {n : Nat} → {Γ : BoundCtx (Ty α) n} → {A : Ty α} → (T : BT Γ A) →
    {Pk : Fin n → Prop} → (x : Fin n) → (b : Bool) → T.TAvoid Pk →
    (T.pruneSlot x b).TAvoid (fun i => Pk i ∨ i = x)
  | _, _, _, .leaf _, _, _, _, _ => trivial
  | _, _, _, .test i hi L R, Pk, x, b, h => by
    obtain ⟨hP, hL, hR⟩ := h
    by_cases e : i = x
    · cases b
      · simpa [BTree.pruneSlot, e] using avoid_pruneB R x false hR
      · simpa [BTree.pruneSlot, e] using avoid_pruneB L x true hL
    · simp only [BTree.pruneSlot, e, ite_false]
      exact ⟨fun h' => h'.elim hP e, avoid_pruneB L x b hL, avoid_pruneB R x b hR⟩
  | _, Γ, _, .req _ _ _ next, Pk, x, b, h => fun s =>
    avoid_monoB _ (fun j ⟨i, e, hq⟩ => hq.elim (fun hp => Or.inl ⟨i, e, hp⟩)
        (fun hx => Or.inr (by rw [← e, hx])))
      (avoid_pruneB (next s) ((s.weaken Γ).toFun x) b (h s))

section Read

variable [∀ k, Preorder (P k)]

local notation "Qd" => Ordered.caseTheory (tTheory (G := G) (gsrc := gsrc) (gtrg := gtrg)
  (K := K) (P := P) (src := src) (trg := trg) (a₀ := a₀))

theorem elimAt_refine {A : Ty α} : ∀ (X : Ty α) {m : Nat} (Δ : BoundCtx (Ty α) m) (i : Fin m),
    Δ.get i = X → ∀ {k k' : (s : Shape X) → Tm Empty Σ' (s.elimCtx Δ).1},
    (∀ s, Refinement TEff.pure Γ₀ Qd (s.elimCtx Δ).2 (k s) (k' s) A) →
    Refinement TEff.pure Γ₀ Qd Δ (elimAt X Δ i k) (elimAt X Δ i k') A
  | .base a, _, _, _, _, _, _, h => h (.atom a)
  | .unit, _, _, _, _, _, _, h => h .unit
  | .empty, _, _, i, hi, _, _, _ => .refl (.abort (varDerivation i hi).toHasType)
  | .coprod X Y, _, Δ, i, hi, _, _, h =>
    Refinement.case (.refl (varDerivation i hi).toHasType)
      (elimAt_refine X (Δ.snoc X) 0 rfl (fun s => h (.inl s)))
      (elimAt_refine Y (Δ.snoc Y) 0 rfl (fun s => h (.inr s)))
  | .product X Y, _, Δ, i, hi, _, _, h =>
    Refinement.let₂ (.refl (varDerivation i hi).toHasType)
      (elimAt_refine Y ((Δ.snoc X).snoc Y) 0 rfl (fun s₂ =>
        elimAt_refine X _ (pairFst s₂ Δ) (pairFst_typed s₂ Δ) (fun s₁ => h (.pair s₁ s₂))))

omit [∀ k, Preorder (P k)] in
theorem eval_ofSymbol_rename {n m : Nat} {Δ : BoundCtx (Ty α) n} {Δ' : BoundCtx (Ty α) m}
    (w : BoundCtx.Renaming Δ Δ') {A : Ty α} (v : Symbol Δ A) (ρ : BoundEnv (CVal α Σ') Δ') :
    (Free.ofSymbol (Φ := Σ') (pe := false) (v.rename w)).eval ρ =
      (Free.ofSymbol (Φ := Σ') (pe := false) v).eval (PreProdProofs.cpullEnv w ρ) := by
  induction v with
  | var i a h =>
    simp only [Symbol.rename, Free.ofSymbol, Free.eval, PreProdProofs.cpullEnv, cast_cast]
  | unit => rfl
  | pair a b iha ihb => exact congrArg₂ Prod.mk iha ihb
  | inl a ih => exact congrArg Sum.inl ih
  | inr b ih => exact congrArg Sum.inr ih

/-- **Running a built body at a reply of shape `s`**: the elimination selects
`s`'s continuation, at an environment that agrees with the reply's atoms on the
fresh slots and with the older slots elsewhere. -/
theorem trun_elimDer (δ : Code Σ' → Bool) {A X : Ty α} (s : Shape X) :
    ∀ {n m : Nat} {Γ' : BoundCtx (Ty α) n} {Δ : BoundCtx (Ty α) m}
    (r : BoundCtx.Renaming Γ' Δ) (i : Fin m) (hi : Δ.get i = X)
    {k : (s : Shape X) → Tm Empty Σ' (s.elimCtx Δ).1}
    (dk : (s : Shape X) → Derivation Σ' Γ₀ (s.elimCtx Δ).2 (k s) A)
    (ρΔ : BoundEnv (CVal α Σ') Δ) (ρ' : BoundEnv (CVal α Σ') (s.extend Γ').2),
    (∀ j, HEq (ρΔ (r.toFun j)) (ρ' ((s.weaken Γ').toFun j))) →
    HEq (ρΔ i) ((Free.ofSymbol (Φ := Σ') (pe := false) (s.symbol Γ')).eval ρ') →
    ∃ ρJ : BoundEnv (CVal α Σ') (s.elimCtx Δ).2,
      (∀ j, HEq (ρJ ((s.elimRen r i hi).toFun j)) (ρ' j)) ∧
      (∀ j, HEq (ρJ ((s.elimWk Δ).toFun j)) (ρΔ j)) ∧
      trun δ (elimDer X Δ i hi dk) ρΔ = trun δ (dk s) ρJ := by
  induction s with
  | atom a =>
    intro n m Γ' Δ r i hi k dk ρΔ ρ' hr hv
    refine ⟨ρΔ, fun j => ?_, fun j => HEq.rfl, rfl⟩
    cases j using Fin.cases with
    | zero => exact hv.trans (cast_heq _ _)
    | succ j => exact hr j
  | unit =>
    intro n m Γ' Δ r i hi k dk ρΔ ρ' hr hv
    exact ⟨ρΔ, hr, fun j => HEq.rfl, rfl⟩
  | @inl A' B' s ih =>
    intro n m Γ' Δ r i hi k dk ρΔ ρ' hr hv
    have hval : cast (congrArg (CVal α Σ') hi) (ρΔ i) =
        (Sum.inl ((Free.ofSymbol (Φ := Σ') (pe := false) (s.symbol Γ')).eval ρ') :
          CVal α Σ' (.coprod A' B')) := eq_of_heq ((cast_heq _ _).trans hv)
    obtain ⟨ρJ, h1, h2, h3⟩ := ih (Δ := Δ.snoc A') (r.comp (BoundCtx.Renaming.succ Δ A')) 0 rfl
      (fun s => dk (.inl s)) (ρΔ.snoc ((Free.ofSymbol (Φ := Σ') (pe := false) (s.symbol Γ')).eval ρ'))
      ρ' (fun j => hr j) HEq.rfl
    refine ⟨ρJ, h1, fun j => h2 j.succ, ?_⟩
    change trun δ (.case (varDerivation i hi) _ _) ρΔ = _
    rw [trun_case, trun_var, pure_bind, hval]
    exact h3
  | @inr A' B' s ih =>
    intro n m Γ' Δ r i hi k dk ρΔ ρ' hr hv
    have hval : cast (congrArg (CVal α Σ') hi) (ρΔ i) =
        (Sum.inr ((Free.ofSymbol (Φ := Σ') (pe := false) (s.symbol Γ')).eval ρ') :
          CVal α Σ' (.coprod A' B')) := eq_of_heq ((cast_heq _ _).trans hv)
    obtain ⟨ρJ, h1, h2, h3⟩ := ih (Δ := Δ.snoc B') (r.comp (BoundCtx.Renaming.succ Δ B')) 0 rfl
      (fun s => dk (.inr s)) (ρΔ.snoc ((Free.ofSymbol (Φ := Σ') (pe := false) (s.symbol Γ')).eval ρ'))
      ρ' (fun j => hr j) HEq.rfl
    refine ⟨ρJ, h1, fun j => h2 j.succ, ?_⟩
    change trun δ (.case (varDerivation i hi) _ _) ρΔ = _
    rw [trun_case, trun_var, pure_bind, hval]
    exact h3
  | @pair A' B' s₁ s₂ ih₁ ih₂ =>
    intro n m Γ' Δ r i hi k dk ρΔ ρ' hr hv
    let ρ₂ : BoundEnv (CVal α Σ') (s₂.extend Γ').2 := PreProdProofs.cpullEnv (s₁.weaken _) ρ'
    let v₁ := (Free.ofSymbol (Φ := Σ') (pe := false) (s₁.symbol (s₂.extend Γ').2)).eval ρ'
    let v₂ := (Free.ofSymbol (Φ := Σ') (pe := false) (s₂.symbol Γ')).eval ρ₂
    have hval : cast (congrArg (CVal α Σ') hi) (ρΔ i) = ((v₁, v₂) : CVal α Σ' (.product A' B')) := by
      refine eq_of_heq ((cast_heq _ _).trans (hv.trans ?_))
      change HEq (((Free.ofSymbol (Φ := Σ') (pe := false) (s₁.symbol _)).eval ρ',
        (Free.ofSymbol (Φ := Σ') (pe := false) ((s₂.symbol Γ').rename (s₁.weaken _))).eval ρ') :
          CVal α Σ' (.product A' B')) _
      rw [eval_ofSymbol_rename]
    obtain ⟨ρJ₂, g1, g2, g3⟩ := ih₂ (Δ := (Δ.snoc A').snoc B')
      ((r.comp (BoundCtx.Renaming.succ Δ A')).comp (BoundCtx.Renaming.succ (Δ.snoc A') B')) 0 rfl
      (fun s₂' => elimDer A' _ (pairFst s₂' Δ) (pairFst_typed s₂' Δ) (fun s₁' => dk (.pair s₁' s₂')))
      ((ρΔ.snoc v₁).snoc v₂) ρ₂ (fun j => (hr j).trans (cast_heq _ _).symm) HEq.rfl
    obtain ⟨ρJ, f1, f2, f3⟩ := ih₁ (Δ := (s₂.elimCtx ((Δ.snoc A').snoc B')).2)
      (s₂.elimRen ((r.comp (BoundCtx.Renaming.succ Δ A')).comp
        (BoundCtx.Renaming.succ (Δ.snoc A') B')) 0 rfl) (pairFst s₂ Δ) (pairFst_typed s₂ Δ)
      (fun s₁' => dk (.pair s₁' s₂)) ρJ₂ ρ' (fun j => (g1 j).trans (cast_heq _ _)) (g2 1)
    refine ⟨ρJ, f1, fun j => (f2 _).trans (g2 _), ?_⟩
    change trun δ (.let₂ (varDerivation i hi) _) ρΔ = _
    rw [trun_let₂, trun_var, pure_bind, hval]
    exact g3.trans f3

/-- At the canonical reply of a shape over fresh codes, a request body runs
that shape's continuation tree at the shape's fresh environment. -/
theorem trun_body_shape (δ : Code Σ' → Bool) {n : Nat} {Γ : BoundCtx (Ty α) n} {A R : Ty α}
    (next : (s : Shape R) → BT (s.extend Γ).2 A) (ρ : BoundEnv (CVal α Σ') Γ) (N : Nat)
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

theorem trun_testB (δ : Code Σ' → Bool) {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} (x : Fin n)
    (hx : Γ.get x = .base a₀) (L R : BT Γ A) (ρ : BoundEnv (CVal α Σ') Γ) :
    trun δ (BTree.test x hx L R).termDer ρ =
      if δ (codeOf ρ x hx) then trun δ L.termDer ρ else trun δ R.termDer ρ := by
  have hc := trun_var δ x hx ρ
  change trun δ (.case (.op (f := (TSig.test : Σ')) (varDerivation x hx))
    (L.termDer.lift (B := .unit)) (R.termDer.lift (B := .unit))) ρ = _
  rw [← trun_lift δ L.termDer ρ (show CVal α Σ' Ty.unit from PUnit.unit),
    ← trun_lift δ R.termDer ρ (show CVal α Σ' Ty.unit from PUnit.unit)]
  unfold trun at hc ⊢
  simp only [LocallyNameless.Derivation.denote]
  rw [hc, pure_bind]
  change (testModel δ).eval TSig.test (codeOf ρ x hx) >>= _ = _
  rw [tag_eval_test]
  cases δ (codeOf ρ x hx)
  · simp only [pure_bind]; rfl
  · simp only [pure_bind]; rfl

/-- The readback invariant: a bare leaf is an opaque (test-indifferent) term, a
semantic condition; any other tree has syntactically test-free leaves. -/
@[expose] def GoodB : {n : Nat} → {Γ : BoundCtx (Ty α) n} → {A : Ty α} → BT Γ A → Prop
  | _, _, _, .leaf d => Indiff d
  | _, _, _, .test _ _ L R => L.TLeaves ∧ R.TLeaves
  | _, _, _, .req _ _ _ next => ∀ s, (next s).TLeaves

theorem goodB_of_tleaves : {n : Nat} → {Γ : BoundCtx (Ty α) n} → {A : Ty α} → (T : BT Γ A) →
    T.TLeaves → GoodB T
  | _, _, _, .leaf d, h => indiff_tfree d h
  | _, _, _, .test _ _ _ _, h => h
  | _, _, _, .req _ _ _ _, h => h

theorem goodB_prune {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} (T : BT Γ A) (x : Fin n)
    (b : Bool) (h : GoodB T) : GoodB (T.pruneSlot x b) := by
  cases T with
  | leaf d => exact h
  | test i hi L R => exact goodB_of_tleaves _ (tleaves_pruneB (BTree.test i hi L R) x b h)
  | req k p v next => exact goodB_of_tleaves _ (tleaves_pruneB (BTree.req k p v next) x b h)

/-- **Splitting a tree on a slot**, for the readback invariant: an opaque leaf
gets the test by `case_insert` and is not pruned. -/
theorem split_equivG {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} (x : Fin n)
    (hx : Γ.get x = .base a₀) (T : BT Γ A) (hg : GoodB T) :
    Equiv TEff.pure Γ₀ Γ T.term
      (BTree.test x hx (T.pruneSlot x true) (T.pruneSlot x false)).term A := by
  cases T with
  | leaf d => exact case_insert x hx d.toHasType
  | test i hi L R => exact split_equivB x hx (BTree.test i hi L R) hg
  | req k p v next => exact split_equivB x hx (BTree.req k p v next) hg

theorem run_splitB (δ : Code Σ' → Bool) {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} (x : Fin n)
    (hx : Γ.get x = .base a₀) (T : BT Γ A) (hg : GoodB T) (ρ : BoundEnv (CVal α Σ') Γ) (b : Bool)
    (hb : δ (codeOf ρ x hx) = b) :
    trun δ T.termDer ρ = trun δ (T.pruneSlot x b).termDer ρ := by
  rw [trun_of_abortEquiv δ _ (BTree.test x hx (T.pruneSlot x true) (T.pruneSlot x false)).termDer
    (.equiv (split_equivG x hx T hg)) ρ, trun_testB, hb]
  cases b <;> rfl

theorem split_reassembleB {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} (x : Fin n)
    (hx : Γ.get x = .base a₀) (T U : BT Γ A) (gT : GoodB T) (gU : GoodB U)
    (hl : Refinement TEff.pure Γ₀ Qd Γ (T.pruneSlot x true).term (U.pruneSlot x true).term A)
    (hr : Refinement TEff.pure Γ₀ Qd Γ (T.pruneSlot x false).term (U.pruneSlot x false).term A) :
    Refinement TEff.pure Γ₀ Qd Γ T.term U.term A :=
  (Refinement.equiv (split_equivG x hx T gT)).trans
    ((Refinement.case (Refinement.refl (test_typed hx))
      (PreProdProofs.refine_rename_at test_renameStable hl (BoundCtx.Renaming.succ Γ .unit))
      (PreProdProofs.refine_rename_at test_renameStable hr (BoundCtx.Renaming.succ Γ .unit))).trans
      (Refinement.equiv (split_equivG x hx U gU).symm))

omit [∀ k, Preorder (P k)] in
/-- Known answers carry into a reply continuation: a test of an older slot in
it is known exactly when it was known before; the fresh atoms are never known. -/
theorem known_fresh {R : Ty α} (s : Shape R) {n : Nat} {Γ : BoundCtx (Ty α) n}
    (ρ : BoundEnv (CVal α Σ') Γ) (N : Nat) (π : Code Σ' → Option Bool)
    (hπ : ∀ c b, π c = some b → ∃ m < N, c = Code.input m) (j : Fin (s.extend Γ).1)
    (hk : Known (MixedProofs.Shape.cfreshEnv s ρ N) π j) :
    ∃ i, (s.weaken Γ).toFun i = j ∧ Known ρ π i := by
  obtain ⟨hj, hs⟩ := hk
  rcases fresh_new s ρ N j hj with ⟨i, rfl⟩ | ⟨m, hm, e⟩
  · refine ⟨i, rfl, ((s.weaken Γ).typed i).symm.trans hj, ?_⟩
    have hc : codeOf (MixedProofs.Shape.cfreshEnv s ρ N) ((s.weaken Γ).toFun i) hj =
        codeOf ρ i (((s.weaken Γ).typed i).symm.trans hj) :=
      eq_of_heq ((cast_heq _ _).trans ((MixedProofs.Shape.cfreshEnv_agree s ρ N i).trans
        (cast_heq _ _).symm))
    rwa [hc] at hs
  · exfalso
    change (π (cast (congrArg (CVal α Σ') hj) (MixedProofs.Shape.cfreshEnv s ρ N j))).isSome at hs
    rw [e] at hs
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hs
    obtain ⟨m', hm', em⟩ := hπ _ b hb
    have := Code.input.inj em
    omega

end Read

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestProofs
