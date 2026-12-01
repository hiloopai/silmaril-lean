module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.Defs
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Substitution
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.Extensional

/-! # Shape extensionality

Repaired equality at a slot of any type follows from equality at every
outer shape of the slot, with the shape's atoms as fresh slots. Products
whose components both contain atoms are handled without exchange: after the
right component is decomposed, the left component is bound again as the
newest slot, and its old slot stays unused.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop

open LocallyNameless (AbortEquiv Equiv HasType Refinement Tm TypedSubst)
open Reply (Γ₀ specialize)
open scoped LetSeq.StraightLine.Structural

variable {α Φ : Type} [HasTy Φ (Ty α)]
set_option backward.isDefEq.respectTransparency false

section Renaming

omit [HasTy Φ (Ty α)]

theorem Symbol.rename_term {n m : Nat} {Δ : BoundCtx (Ty α) n} {Δ' : BoundCtx (Ty α) m}
    (ρ : BoundCtx.Renaming Δ Δ') {A : Ty α} (v : Symbol Δ A) :
    ((v.rename ρ).term : Tm Empty Φ m) = v.term.rename ρ.toFun := by
  induction v <;> simp [Symbol.rename, Symbol.term, *]

theorem Symbol.rename_congr {n m : Nat} {Δ : BoundCtx (Ty α) n} {Δ' : BoundCtx (Ty α) m}
    {ρ σ : BoundCtx.Renaming Δ Δ'} (h : ∀ i, ρ.toFun i = σ.toFun i) {A : Ty α}
    (v : Symbol Δ A) : v.rename ρ = v.rename σ := by
  induction v with
  | var i a hi => simp only [Symbol.rename, h i]
  | unit => rfl
  | pair _ _ iha ihb => simp only [Symbol.rename, iha, ihb]
  | inl _ ih => simp only [Symbol.rename, ih]
  | inr _ ih => simp only [Symbol.rename, ih]

theorem Symbol.rename_rename {n m k : Nat} {Δ : BoundCtx (Ty α) n} {Δ' : BoundCtx (Ty α) m}
    {Δ'' : BoundCtx (Ty α) k} (ρ : BoundCtx.Renaming Δ Δ') (σ : BoundCtx.Renaming Δ' Δ'')
    {A : Ty α} (v : Symbol Δ A) : (v.rename ρ).rename σ = v.rename (ρ.comp σ) := by
  induction v with
  | var => rfl
  | unit => rfl
  | pair _ _ iha ihb => simp only [Symbol.rename, iha, ihb]
  | inl _ ih => simp only [Symbol.rename, ih]
  | inr _ ih => simp only [Symbol.rename, ih]

theorem Shape.weaken_natural {R : Ty α} (s : Shape R) {n m : Nat} {Δ : BoundCtx (Ty α) n}
    {Δ' : BoundCtx (Ty α) m} (ρ : BoundCtx.Renaming Δ Δ') (i : Fin n) :
    (s.extendRen ρ).toFun ((s.weaken Δ).toFun i) = (s.weaken Δ').toFun (ρ.toFun i) := by
  induction s generalizing n m with
  | atom => rfl
  | unit => rfl
  | pair s₁ s₂ ih₁ ih₂ =>
    change (s₁.extendRen (s₂.extendRen ρ)).toFun ((s₁.weaken _).toFun ((s₂.weaken Δ).toFun i)) =
      (s₁.weaken _).toFun ((s₂.weaken Δ').toFun (ρ.toFun i))
    rw [ih₁, ih₂]
  | inl _ ih => exact ih ρ i
  | inr _ ih => exact ih ρ i

theorem Shape.symbol_natural {R : Ty α} (s : Shape R) {n m : Nat} {Δ : BoundCtx (Ty α) n}
    {Δ' : BoundCtx (Ty α) m} (ρ : BoundCtx.Renaming Δ Δ') :
    (s.symbol Δ).rename (s.extendRen ρ) = s.symbol Δ' := by
  induction s generalizing n m with
  | atom => rfl
  | unit => rfl
  | pair s₁ s₂ ih₁ ih₂ =>
    change Symbol.pair ((s₁.symbol _).rename (s₁.extendRen (s₂.extendRen ρ)))
        (((s₂.symbol Δ).rename (s₁.weaken _)).rename (s₁.extendRen (s₂.extendRen ρ))) =
      Symbol.pair (s₁.symbol _) ((s₂.symbol Δ').rename (s₁.weaken _))
    rw [ih₁, Symbol.rename_rename, ← ih₂ ρ, Symbol.rename_rename]
    congr 1
    exact Symbol.rename_congr (fun i => Shape.weaken_natural s₁ (s₂.extendRen ρ) i) _
  | inl _ ih => exact congrArg Symbol.inl (ih ρ)
  | inr _ ih => exact congrArg Symbol.inr (ih ρ)

theorem Shape.weaken_injective {R : Ty α} (s : Shape R) {n : Nat} (Δ : BoundCtx (Ty α) n) :
    Function.Injective (s.weaken Δ).toFun := by
  induction s generalizing n with
  | atom => exact Fin.succ_injective _
  | unit => exact fun _ _ h => h
  | pair s₁ s₂ ih₁ ih₂ => exact (ih₁ _).comp (ih₂ Δ)
  | inl _ ih => exact ih Δ
  | inr _ ih => exact ih Δ

/-- The value of a shape reads only its fresh slots. -/
theorem Shape.symbol_bsubst {R : Ty α} (s : Shape R) {n k : Nat} (Δ : BoundCtx (Ty α) n)
    (σ τ : Fin (s.extend Δ).1 → Tm Empty Φ k)
    (h : ∀ x, (∀ j, x ≠ (s.weaken Δ).toFun j) → σ x = τ x) :
    (s.symbol Δ).term.bsubst σ = (s.symbol Δ).term.bsubst τ := by
  induction s generalizing n k with
  | atom a => exact h ⟨0, Nat.succ_pos n⟩ (fun j hj => Fin.succ_ne_zero j hj.symm)
  | unit => rfl
  | pair s₁ s₂ ih₁ ih₂ =>
    change Tm.pair ((s₁.symbol _).term.bsubst σ)
        (((s₂.symbol Δ).rename (s₁.weaken _)).term.bsubst σ) =
      Tm.pair ((s₁.symbol _).term.bsubst τ) (((s₂.symbol Δ).rename (s₁.weaken _)).term.bsubst τ)
    congr 1
    · apply ih₁
      intro x hx
      apply h x
      intro j hj
      exact hx _ hj
    · erw [Symbol.rename_term, Tm.bsubst_rename, Tm.bsubst_rename]
      apply ih₂
      intro x hx
      apply h
      intro j hj
      exact hx j ((Shape.weaken_injective s₁ _) hj)
  | inl _ ih => exact congrArg Tm.inl (ih Δ σ τ h)
  | inr _ ih => exact congrArg Tm.inr (ih Δ σ τ h)

end Renaming

theorem Shape.open_typed {R : Ty α} (s : Shape R) {n : Nat} {Δ : BoundCtx (Ty α) n}
    {t : Tm Empty Φ (n + 1)} {D : Ty α} (ht : HasType Φ Γ₀ (Δ.snoc R) t D) :
    HasType Φ Γ₀ (s.extend Δ).2 (s.open Δ t) D := by
  apply ht.bsubst
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact symbol_typed (s.symbol Δ)
  · change HasType Φ Γ₀ (s.extend Δ).2 (.bv ((s.weaken Δ).toFun j)) (Δ.get j)
    rw [← (s.weaken Δ).typed j]
    exact .bv

section Pull

/-- Rebind slot `k` as the newest slot. -/
def pull {m : Nat} (k : Fin m) : Fin m → Tm Empty Φ (m + 1) :=
  fun j => if j = k then .bv 0 else .bv j.succ

theorem pull_typed {m : Nat} {E : BoundCtx (Ty α) m} {k : Fin m} {A D : Ty α}
    (hk : E.get k = A) {t : Tm Empty Φ m} (ht : HasType Φ Γ₀ E t D) :
    HasType Φ Γ₀ (E.snoc A) (t.bsubst (pull k)) D := by
  apply ht.bsubst
  intro j
  unfold pull
  split
  · subst j
    rw [← hk]
    exact .bv
  · exact .bv

theorem pull_equiv {m : Nat} {E : BoundCtx (Ty α) m} {k : Fin m} {A D : Ty α}
    (hk : E.get k = A) {t : Tm Empty Φ m} (ht : HasType Φ Γ₀ E t D) :
    Equiv false Γ₀ E t (.let₁ (.bv k) (t.bsubst (pull k))) D := by
  have slot : HasType Φ Γ₀ E (.bv k) A := hk ▸ .bv
  have beta := Equiv.letBeta (pureEff := false) .bv slot (pull_typed hk ht)
  have back : Tm.instantiate (t.bsubst (pull k)) (.bv k) = t := by
    rw [Tm.instantiate, Tm.bsubst_comp]
    refine (Tm.bsubst_congr (σ' := Tm.bv) (fun j => ?_) t).trans (Tm.bsubst_id t)
    unfold pull
    split
    · subst j
      rfl
    · rfl
  rw [back] at beta
  exact beta.symm

theorem pull_slot {m : Nat} {E : BoundCtx (Ty α) m} {k : Fin m} {A D : Ty α}
    (hk : E.get k = A) {t u : Tm Empty Φ m} (ht : HasType Φ Γ₀ E t D) (hu : HasType Φ Γ₀ E u D)
    (h : AbortEquiv false Γ₀ (E.snoc A) (t.bsubst (pull k)) (u.bsubst (pull k)) D) :
    AbortEquiv false Γ₀ E t u D :=
  (Refinement.equiv (pull_equiv hk ht)).trans
    ((Refinement.let₁ (Refinement.refl (hk ▸ .bv)) h).trans (AbortEquiv.symm (.equiv (pull_equiv hk hu))))

end Pull

section Open

omit [HasTy Φ (Ty α)]

theorem atom_open (a : α) {n : Nat} (Δ : BoundCtx (Ty α) n) (t : Tm Empty Φ (n + 1)) :
    (Shape.atom a).open Δ t = t :=
  (Tm.bsubst_congr (σ' := Tm.bv) (Fin.cases rfl (fun _ => rfl)) t).trans (Tm.bsubst_id t)

theorem inl_open {A B : Ty α} (s : Shape A) {n : Nat} (Δ : BoundCtx (Ty α) n)
    (t : Tm Empty Φ (n + 1)) :
    (Shape.inl (B := B) s).open Δ t = s.open Δ (specialize t (.inl (.bv 0))) := by
  unfold Shape.open specialize
  rw [Tm.bsubst_comp]
  exact Tm.bsubst_congr (Fin.cases rfl (fun _ => rfl)) t

theorem inr_open {A B : Ty α} (s : Shape B) {n : Nat} (Δ : BoundCtx (Ty α) n)
    (t : Tm Empty Φ (n + 1)) :
    (Shape.inr (A := A) s).open Δ t = s.open Δ (specialize t (.inr (.bv 0))) := by
  unfold Shape.open specialize
  rw [Tm.bsubst_comp]
  exact Tm.bsubst_congr (Fin.cases rfl (fun _ => rfl)) t

/-- Decomposing the right component, rebinding the left component and
decomposing it agrees with the pair shape, up to the unused old slot. -/
theorem pair_open {A B : Ty α} (s₁ : Shape A) (s₂ : Shape B) {n : Nat}
    (Γ : BoundCtx (Ty α) n) (t : Tm Empty Φ (n + 1)) :
    s₁.open (s₂.extend (Γ.snoc A)).2
        ((s₂.open (Γ.snoc A) (pairBody t)).bsubst (pull ((s₂.weaken (Γ.snoc A)).toFun 0))) =
      ((Shape.pair s₁ s₂).open Γ t).rename
        (s₁.extendRen (s₂.extendRen (BoundCtx.Renaming.succ Γ A))).toFun := by
  unfold Shape.open pairBody
  rw [Tm.bsubst_comp, Tm.bsubst_comp, Tm.bsubst_comp, Tm.rename_bsubst]
  apply Tm.bsubst_congr
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.cases_zero, Tm.bsubst]
    rw [show ((s₁.pair s₂).symbol Γ).term =
        Tm.pair (s₁.symbol (s₂.extend Γ).2).term ((s₂.symbol Γ).rename (s₁.weaken _)).term from rfl,
      Tm.rename_pair]
    congr 1
    · rw [← Symbol.rename_term, Shape.symbol_natural]
      show Tm.bsubst _ (Tm.bv ((s₂.weaken (Γ.snoc A)).toFun 0)) = _
      simp [pull]
    · rw [← Symbol.rename_term, Symbol.rename_rename,
        Symbol.rename_congr (σ := (s₂.extendRen (BoundCtx.Renaming.succ Γ A)).comp (s₁.weaken _))
          (fun i => Shape.weaken_natural s₁ _ i),
        ← Symbol.rename_rename, Shape.symbol_natural, Symbol.rename_term,
        Shape.symbol_bsubst s₂ (Γ.snoc A) _
          (fun i => Tm.bv ((s₁.weaken (s₂.extend (Γ.snoc A)).2).toFun i)),
        Tm.bsubst_bv_eq_rename]
      intro x hx
      have ne : x ≠ (s₂.weaken (Γ.snoc A)).toFun 0 := hx 0
      simp [pull, ne]
  · have ne : (s₂.weaken (Γ.snoc A)).toFun j.succ ≠ (s₂.weaken (Γ.snoc A)).toFun 0 :=
      fun h => Fin.succ_ne_zero j (Shape.weaken_injective s₂ _ h)
    simp only [Fin.cases_succ, Tm.bsubst, pull, ne, ite_false, Tm.rename]
    congr 1
    change _ = (s₁.extendRen (s₂.extendRen _)).toFun ((s₁.weaken _).toFun ((s₂.weaken Γ).toFun j))
    rw [Shape.weaken_natural s₁, Shape.weaken_natural s₂]
    rfl

end Open

/-- Shape extensionality: repaired equality at a slot of any type follows from
equality at every outer shape of the slot. The ambient context is arbitrary
and the bodies may have effects. -/
theorem shape_ext (X : Ty α) {n : Nat} {Γ : BoundCtx (Ty α) n} {D : Ty α}
    {t u : Tm Empty Φ (n + 1)}
    (dt : HasType Φ Γ₀ (Γ.snoc X) t D) (du : HasType Φ Γ₀ (Γ.snoc X) u D)
    (h : ∀ s : Shape X, AbortEquiv false Γ₀ (s.extend Γ).2 (s.open Γ t) (s.open Γ u) D) :
    AbortEquiv false Γ₀ (Γ.snoc X) t u D := by
  induction X generalizing n with
  | base a =>
    have := h (.atom a)
    rwa [atom_open, atom_open] at this
  | unit =>
    exact (Refinement.equiv (unit_replay dt)).trans
      ((abortEquiv_lift (h .unit)).trans (AbortEquiv.symm (.equiv (unit_replay du))))
  | empty => exact .equiv (empty_slot dt du)
  | coprod A B iha ihb =>
    have left := iha (dt.bsubst (Fin.cases (.inl .bv) (fun _ => .bv)))
      (du.bsubst (Fin.cases (.inl .bv) (fun _ => .bv))) (fun s => by
        have := h (.inl s)
        rwa [inl_open, inl_open] at this)
    have right := ihb (dt.bsubst (Fin.cases (.inr .bv) (fun _ => .bv)))
      (du.bsubst (Fin.cases (.inr .bv) (fun _ => .bv))) (fun s => by
        have := h (.inr s)
        rwa [inr_open, inr_open] at this)
    exact (Refinement.equiv (split_slot dt)).trans
      ((Refinement.case (Refinement.refl .bv) (abortEquiv_underBinder left)
        (abortEquiv_underBinder right)).trans (AbortEquiv.symm (.equiv (split_slot du))))
  | product A B iha ihb =>
    have pt := pairBody_typed dt
    have pu := pairBody_typed du
    have parts : AbortEquiv false Γ₀ ((Γ.snoc A).snoc B) (pairBody t) (pairBody u) D := by
      apply ihb pt pu
      intro s₂
      have hk : (s₂.extend (Γ.snoc A)).2.get ((s₂.weaken (Γ.snoc A)).toFun 0) = A :=
        (s₂.weaken (Γ.snoc A)).typed 0
      have qt := s₂.open_typed pt
      have qu := s₂.open_typed pu
      apply pull_slot hk qt qu
      apply iha (pull_typed hk qt) (pull_typed hk qu)
      intro s₁
      have hp := abortEquiv_rename (h (.pair s₁ s₂))
        (s₁.extendRen (s₂.extendRen (BoundCtx.Renaming.succ Γ A)))
      rwa [← pair_open, ← pair_open] at hp
    exact (Refinement.equiv (pair_replay dt)).trans
      ((Refinement.let₂ (Refinement.refl .bv) (abortEquiv_underTwoBinders parts)).trans
        (AbortEquiv.symm (.equiv (pair_replay du))))

end Silmaril.Isotope.LetCase.Structural.Finite.Stop
