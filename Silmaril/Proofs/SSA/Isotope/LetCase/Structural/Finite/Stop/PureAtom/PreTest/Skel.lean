module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.Skel.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.Branch
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreFin.Look

/-! # Proofs: pruning a skeleton inside the branches of a test

- `prune_known`: replacing every test of `x` in a renamed skeleton term by the
  known injection of a payload slot `j` is derivably the renamed term of the
  pruned skeleton. A test of `x` becomes `case inl(j) of …`, reduced by case and
  `let` beta; the dropped branch is never compared. The statement is
  generalized over the renaming, so it follows `x` below request binders and
  below the payload binders of other tests;
- `test_prune`: **`case test(x) of inl _ => L | inr _ => R ≡
  case test(x) of inl _ => pruneSlot x true L | inr _ => pruneSlot x false R`**,
  by `branch_known` and `prune_known`.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestProofs

open LocallyNameless (Equiv HasType Pure Tm)
open Reply (Γ₀)
open PreProd (PrSig PTy)
open PreTest

set_option backward.isDefEq.respectTransparency false

variable {α : Type} {K : Type} {G : Type} {gsrc : G → Ty α} {gtrg : G → PTy α} {P : K → Type}
  {src trg : K → Ty α} {a₀ : α}

local notation "Σ'" => TSig G gsrc gtrg K P src trg a₀
local notation "SK" => Skel G gsrc gtrg K P src trg a₀

/-- The injection selected by a branch. -/
@[expose] def injB {n : Nat} (b : Bool) (t : Tm Empty Σ' n) : Tm Empty Σ' n :=
  bif b then .inl t else .inr t

theorem injB_lift {n : Nat} (b : Bool) (t : Tm Empty Σ' n) : (injB b t).lift = injB b t.lift := by
  cases b <;> rfl

theorem tfree_rename : {n m : Nat} → (t : Tm Empty Σ' n) → (ρ : Fin n → Fin m) → TFree t →
    TFree (t.rename ρ)
  | _, _, .fv x, _, _ => x.elim
  | _, _, .bv _, _, _ => trivial
  | _, _, .unit, _, _ => trivial
  | _, _, .op _ a, ρ, h => ⟨h.1, tfree_rename a ρ h.2⟩
  | _, _, .let₁ a b, ρ, h => ⟨tfree_rename a ρ h.1, tfree_rename b _ h.2⟩
  | _, _, .pair a b, ρ, h => ⟨tfree_rename a ρ h.1, tfree_rename b ρ h.2⟩
  | _, _, .let₂ a b, ρ, h => ⟨tfree_rename a ρ h.1, tfree_rename b _ h.2⟩
  | _, _, .inl a, ρ, h => tfree_rename a ρ h
  | _, _, .inr a, ρ, h => tfree_rename a ρ h
  | _, _, .case e l r, ρ, h => ⟨tfree_rename e ρ h.1, tfree_rename l _ h.2.1, tfree_rename r _ h.2.2⟩
  | _, _, .abort a, ρ, h => tfree_rename a ρ h

/-- A test-free term has no test to replace. -/
theorem replTest_tfree (ix : Nat) : {m : Nat} → (k : Nat) → (R : Tm Empty Σ' m) →
    (t : Tm Empty Σ' m) → TFree t → replTest ix k R t = t
  | _, _, _, .fv _, _ => rfl
  | _, _, _, .bv _, _ => rfl
  | _, _, _, .unit, _ => rfl
  | _, k, R, .op f a, h => by
    have ih := replTest_tfree ix k R a h.2
    cases f with
    | gen g => exact congrArg (Tm.op _) ih
    | prim key p =>
      cases key with
      | inl k' => exact congrArg (Tm.op _) ih
      | inr u => exact absurd h.1 (by simp [isTest])
  | _, k, R, .let₁ a b, h =>
    congrArg₂ Tm.let₁ (replTest_tfree ix k R a h.1) (replTest_tfree ix (k + 1) R.lift b h.2)
  | _, k, R, .pair a b, h =>
    congrArg₂ Tm.pair (replTest_tfree ix k R a h.1) (replTest_tfree ix k R b h.2)
  | _, k, R, .let₂ a b, h =>
    congrArg₂ Tm.let₂ (replTest_tfree ix k R a h.1) (replTest_tfree ix (k + 2) R.lift.lift b h.2)
  | _, k, R, .inl a, h => congrArg Tm.inl (replTest_tfree ix k R a h)
  | _, k, R, .inr a, h => congrArg Tm.inr (replTest_tfree ix k R a h)
  | _, k, R, .case e l r, h => by
    change Tm.case _ _ _ = _
    rw [replTest_tfree ix k R e h.1, replTest_tfree ix (k + 1) R.lift l h.2.1,
      replTest_tfree ix (k + 1) R.lift r h.2.2]
  | _, k, R, .abort a, h => congrArg Tm.abort (replTest_tfree ix k R a h)

theorem projTerm_tfree {n : Nat} {T : Ty α} {a : α} (p : LeafPath T a) {t : Tm Empty Σ' n}
    (h : TFree t) : TFree (projTerm p t) := by
  induction p generalizing t with
  | here => exact h
  | fst p ih => exact ih ⟨h, trivial⟩
  | snd p ih => exact ih ⟨h, trivial⟩

/-- **Symbolic operands call no test**: their only calls are pure generators. -/
theorem free_tfree {n : Nat} {Γ : BoundCtx (Ty α) n} {B : Ty α} (v : Free Σ' false Γ B) :
    TFree v.term := by
  induction v with
  | var => trivial
  | unit => trivial
  | pair _ _ iha ihb => exact ⟨iha, ihb⟩
  | inl _ ih => exact ih
  | inr _ ih => exact ih
  | app f hf _ _ p x ih =>
    cases f with
    | gen g => exact projTerm_tfree p ⟨rfl, ih⟩
    | prim key q => cases hf

theorem lift_rename_up {n m : Nat} (t : Tm Empty Σ' n) (w : Fin n → Fin m) :
    (t.lift).rename (Tm.up w) = t.rename (fun i => (w i).succ) := by
  rw [Tm.rename_lift, Tm.lift, Tm.rename_comp]

theorem leaf_tfree {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} {t u : Tm Empty Σ' n}
    (dt : LocallyNameless.Derivation Σ' Γ₀ Γ t A) (du : LocallyNameless.Derivation Σ' Γ₀ Γ u A)
    (ht : TFree t) (hu : TFree u) (s : Bool) :
    TFree ((Skel.leaf (G := G) (gsrc := gsrc) (gtrg := gtrg) (K := K) (P := P) (src := src)
      (trg := trg) (a₀ := a₀) dt du ht hu).term s) := by
  cases s
  · exact hu
  · exact ht

/-- **Pruning under a known payload**, generalized over the renaming. -/
theorem prune_known : {n : Nat} → {Γ : BoundCtx (Ty α) n} → {A : Ty α} → (L : SK Γ A) →
    (s : Bool) → {n' : Nat} → {Γ' : BoundCtx (Ty α) n'} → (w : BoundCtx.Renaming Γ Γ') →
    (x : Fin n) → (∀ i, w.toFun i = w.toFun x → i = x) → (b : Bool) → (j : Fin n') →
    Γ'.get j = .unit → (ix k : Nat) → (w.toFun x).val = k + ix →
    Equiv TEff.pure Γ₀ Γ' (replTest ix k (injB b (.bv j)) ((L.term s).rename w.toFun))
      (((L.pruneSlot x b).term s).rename w.toFun) A
  | _, _, _, .leaf dt du ht hu, s, _, _, w, _, _, _, _, _, _, _, _ => by
    rw [replTest_tfree _ _ _ _ (tfree_rename _ _ (leaf_tfree dt du ht hu s))]
    exact .refl (((Skel.leaf dt du ht hu).termDer s).toHasType.rename w)
  | _, Γ, _, .test i hi L R, s, _, Γ', w, x, hinj, b, j, hj, ix, k, hk => by
    let w₁ : BoundCtx.Renaming Γ (Γ'.snoc .unit) := w.comp (BoundCtx.Renaming.succ Γ' .unit)
    have hinj₁ : ∀ i, w₁.toFun i = w₁.toFun x → i = x := fun i e => hinj i (Fin.succ_inj.mp e)
    have hj₁ : (Γ'.snoc .unit).get j.succ = .unit := hj
    have hk₁ : (w₁.toFun x).val = (k + 1) + ix := by
      change (w.toFun x).succ.val = _
      simp only [Fin.val_succ]
      omega
    have ihL := prune_known L s w₁ x hinj₁ b j.succ hj₁ ix (k + 1) hk₁
    have ihR := prune_known R s w₁ x hinj₁ b j.succ hj₁ ix (k + 1) hk₁
    have eb : (injB b (Tm.bv j : Tm Empty Σ' _)).lift = injB b (.bv j.succ) := by cases b <;> rfl
    rw [← eb] at ihL ihR
    have eL : ((L.term s).lift).rename (Tm.up w.toFun) = (L.term s).rename w₁.toFun :=
      lift_rename_up _ _
    have eR : ((R.term s).lift).rename (Tm.up w.toFun) = (R.term s).rename w₁.toFun :=
      lift_rename_up _ _
    by_cases e : i = x
    · subst e
      have hjb : HasType Σ' Γ₀ Γ' (.bv j) .unit := hj ▸ .bv
      change Equiv _ _ _ (Tm.case (if (w.toFun i).val = k + ix then _ else _)
        (replTest ix (k + 1) (injB b (.bv j)).lift (((L.term s).lift).rename (Tm.up w.toFun)))
        (replTest ix (k + 1) (injB b (.bv j)).lift (((R.term s).lift).rename (Tm.up w.toFun))))
        (((Skel.test i hi L R).pruneSlot i b).term s |>.rename w.toFun) _
      rw [ite_eq_left_of_eq_true _ _ (eq_true hk), eL, eR]
      have hpL := ihL.hasType
      have hpR := ihR.hasType
      cases b with
      | true =>
        have hp : (Skel.test i hi L R).pruneSlot i true = L.pruneSlot i true := by
          simp [Skel.pruneSlot]
        rw [hp]
        change Equiv _ _ _ (Tm.case (.inl (.bv j)) _ _) (((L.pruneSlot i true).term s).rename w.toFun) _
        have beta := (Equiv.caseBetaL (pureEff := TEff.pure) hjb hpL.2 hpR.1).trans
          (Equiv.letBeta .bv hjb hpL.2)
        have inst : (((L.pruneSlot i true).term s).rename w₁.toFun).instantiate (.bv j) =
            ((L.pruneSlot i true).term s).rename w.toFun := by
          rw [show w₁.toFun = fun i => (w.toFun i).succ from rfl, ← Tm.rename_comp]
          exact PreFinProofs.lift_instantiate _ _
        rw [inst] at beta
        exact (Equiv.case (.refl (.inl hjb)) ihL (.refl hpR.1)).trans beta
      | false =>
        have hp : (Skel.test i hi L R).pruneSlot i false = R.pruneSlot i false := by
          simp [Skel.pruneSlot]
        rw [hp]
        change Equiv _ _ _ (Tm.case (.inr (.bv j)) _ _) (((R.pruneSlot i false).term s).rename w.toFun) _
        have beta := (Equiv.caseBetaR (pureEff := TEff.pure) hjb hpL.1 hpR.2).trans
          (Equiv.letBeta .bv hjb hpR.2)
        have inst : (((R.pruneSlot i false).term s).rename w₁.toFun).instantiate (.bv j) =
            ((R.pruneSlot i false).term s).rename w.toFun := by
          rw [show w₁.toFun = fun i => (w.toFun i).succ from rfl, ← Tm.rename_comp]
          exact PreFinProofs.lift_instantiate _ _
        rw [inst] at beta
        exact (Equiv.case (.refl (.inr hjb)) (.refl hpL.1) ihR).trans beta
    · have ne : ¬ (w.toFun i).val = k + ix := fun h' => e (hinj i (Fin.ext (h'.trans hk.symm)))
      change Equiv _ _ _ (Tm.case (if (w.toFun i).val = k + ix then _ else _)
        (replTest ix (k + 1) (injB b (.bv j)).lift (((L.term s).lift).rename (Tm.up w.toFun)))
        (replTest ix (k + 1) (injB b (.bv j)).lift (((R.term s).lift).rename (Tm.up w.toFun))))
        (((Skel.test i hi L R).pruneSlot x b).term s |>.rename w.toFun) _
      rw [ite_eq_right_of_eq_false _ _ (eq_false ne), eL, eR]
      have hp : (Skel.test i hi L R).pruneSlot x b = .test i hi (L.pruneSlot x b) (R.pruneSlot x b) := by
        simp [Skel.pruneSlot, e]
      rw [hp]
      change Equiv _ _ _ _ (Tm.case _ ((((L.pruneSlot x b).term s).lift).rename (Tm.up w.toFun))
        ((((R.pruneSlot x b).term s).lift).rename (Tm.up w.toFun))) _
      rw [lift_rename_up, lift_rename_up]
      have ht : HasType Σ' Γ₀ Γ' (.op (TSig.test : Σ') (.bv (w.toFun i))) Bit :=
        test_typed ((w.typed i).trans hi)
      exact Equiv.case (.refl ht) ihL ihR
  | _, Γ, _, .req kk p q v a ha N, s, _, Γ', w, x, hinj, b, j, hj, ix, k, hk => by
    let w₁ := w.up (trg kk)
    have hinj₁ : ∀ i', w₁.toFun i' = w₁.toFun x.succ → i' = x.succ := fun i' e => by
      cases i' using Fin.cases with
      | zero => exact absurd e (Fin.succ_ne_zero _).symm
      | succ i' => exact congrArg Fin.succ (hinj i' (Fin.succ_inj.mp e))
    have hk₁ : (w₁.toFun x.succ).val = (k + 1) + ix := by
      change (w.toFun x).succ.val = _
      simp only [Fin.val_succ]
      omega
    have ih := prune_known N s w₁ x.succ hinj₁ b j.succ hj ix (k + 1) hk₁
    have eb : (injB b (Tm.bv j : Tm Empty Σ' _)).lift = injB b (.bv j.succ) := by cases b <;> rfl
    rw [← eb] at ih
    have hvt : TFree ((v.term).rename w.toFun) := tfree_rename _ _ (free_tfree v)
    have hv : HasType Σ' Γ₀ Γ' ((v.term).rename w.toFun) (src kk) := v.derivation.toHasType.rename w
    change Equiv _ _ _ (Tm.let₁ (Tm.op _ (replTest ix k (injB b (.bv j)) ((v.term).rename w.toFun)))
      (replTest ix (k + 1) (injB b (.bv j)).lift ((N.term s).rename (Tm.up w.toFun)))) _ _
    rw [replTest_tfree _ _ _ _ hvt]
    exact .let₁ (.refl (.op (f := (TSig.eprim kk (bif s then p else q) : Σ')) hv)) ih

  | _, Γ, _, .req2 kk p q v a c ha N, s, _, Γ', w, x, hinj, b, j, hj, ix, k, hk => by
    let w₂ := (w.up (.base a)).up (.base c)
    have hinj₂ : ∀ i', w₂.toFun i' = w₂.toFun x.succ.succ → i' = x.succ.succ := fun i' e => by
      cases i' using Fin.cases with
      | zero => exact absurd e (Fin.succ_ne_zero _).symm
      | succ i' =>
        cases i' using Fin.cases with
        | zero => exact absurd (Fin.succ_inj.mp e) (Fin.succ_ne_zero _).symm
        | succ i' =>
          exact congrArg (fun z => Fin.succ (Fin.succ z))
            (hinj i' (Fin.succ_inj.mp (Fin.succ_inj.mp e)))
    have hk₂ : (w₂.toFun x.succ.succ).val = (k + 2) + ix := by
      change (w.toFun x).succ.succ.val = _
      simp only [Fin.val_succ]
      omega
    have ih := prune_known N s w₂ x.succ.succ hinj₂ b j.succ.succ hj ix (k + 2) hk₂
    have eb : (injB b (Tm.bv j : Tm Empty Σ' _)).lift.lift = injB b (.bv j.succ.succ) := by
      cases b <;> rfl
    rw [← eb] at ih
    have hvt : TFree ((v.term).rename w.toFun) := tfree_rename _ _ (free_tfree v)
    have hv : HasType Σ' Γ₀ Γ' ((v.term).rename w.toFun) (src kk) := v.derivation.toHasType.rename w
    have hop : HasType Σ' Γ₀ Γ' (.op (TSig.eprim kk (bif s then p else q) : Σ')
        ((v.term).rename w.toFun)) (.product (.base a) (.base c)) :=
      ha ▸ .op (f := (TSig.eprim kk (bif s then p else q) : Σ')) hv
    change Equiv _ _ _ (Tm.let₂ (Tm.op _ (replTest ix k (injB b (.bv j)) ((v.term).rename w.toFun)))
      (replTest ix (k + 2) (injB b (.bv j)).lift.lift
        ((N.term s).rename (Tm.up (Tm.up w.toFun))))) _ _
    rw [replTest_tfree _ _ _ _ hvt]
    exact .let₂ (.refl hop) ih

  | _, Γ, _, .reqS kk p q v a c ha L R, s, _, Γ', w, x, hinj, b, j, hj, ix, k, hk => by
    have hinj₁ : ∀ (X : Ty α) (i' : Fin _), (w.up X).toFun i' = (w.up X).toFun x.succ →
        i' = x.succ := fun X i' e => by
      cases i' using Fin.cases with
      | zero => exact absurd e (Fin.succ_ne_zero _).symm
      | succ i' => exact congrArg Fin.succ (hinj i' (Fin.succ_inj.mp e))
    have hk₁ : ∀ X : Ty α, ((w.up X).toFun x.succ).val = (k + 1) + ix := fun X => by
      change (w.toFun x).succ.val = _
      simp only [Fin.val_succ]
      omega
    have ihL := prune_known L s (w.up (.base a)) x.succ (hinj₁ _) b j.succ hj ix (k + 1) (hk₁ _)
    have ihR := prune_known R s (w.up (.base c)) x.succ (hinj₁ _) b j.succ hj ix (k + 1) (hk₁ _)
    have eb : (injB b (Tm.bv j : Tm Empty Σ' _)).lift = injB b (.bv j.succ) := by cases b <;> rfl
    rw [← eb] at ihL ihR
    have hvt : TFree ((v.term).rename w.toFun) := tfree_rename _ _ (free_tfree v)
    have hv : HasType Σ' Γ₀ Γ' ((v.term).rename w.toFun) (src kk) := v.derivation.toHasType.rename w
    have hop : HasType Σ' Γ₀ Γ' (.op (TSig.eprim kk (bif s then p else q) : Σ')
        ((v.term).rename w.toFun)) (.coprod (.base a) (.base c)) :=
      ha ▸ .op (f := (TSig.eprim kk (bif s then p else q) : Σ')) hv
    change Equiv _ _ _ (Tm.case (Tm.op _ (replTest ix k (injB b (.bv j)) ((v.term).rename w.toFun)))
      (replTest ix (k + 1) (injB b (.bv j)).lift ((L.term s).rename (Tm.up w.toFun)))
      (replTest ix (k + 1) (injB b (.bv j)).lift ((R.term s).rename (Tm.up w.toFun)))) _ _
    rw [replTest_tfree _ _ _ _ hvt]
    exact .case (.refl hop) ihL ihR

/-- **Pruning both branches of a test**, derivably. -/
theorem test_prune {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} (x : Fin n)
    (hx : Γ.get x = .base a₀) (L R : SK Γ A) (s : Bool) :
    Equiv TEff.pure Γ₀ Γ ((Skel.test x hx L R).term s)
      ((Skel.test x hx (L.pruneSlot x true) (R.pruneSlot x false)).term s) A := by
  have known := branch_known x hx ((L.termDer s).lift (B := .unit)).toHasType
    ((R.termDer s).lift (B := .unit)).toHasType
  have kL := prune_known L s (BoundCtx.Renaming.succ Γ .unit) x (fun i e => Fin.succ_inj.mp e)
    true 0 rfl x.val 1 (by change x.val + 1 = 1 + x.val; omega)
  have kR := prune_known R s (BoundCtx.Renaming.succ Γ .unit) x (fun i e => Fin.succ_inj.mp e)
    false 0 rfl x.val 1 (by change x.val + 1 = 1 + x.val; omega)
  have ht : HasType Σ' Γ₀ Γ (.op (TSig.test : Σ') (.bv x)) Bit := test_typed hx
  exact known.trans (Equiv.case (.refl ht) kL kR)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestProofs
