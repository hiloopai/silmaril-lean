module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Reparam.SilentEntry.Defs
public import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Reparam.Silent
public import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Silent
public import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.InlineRow
public import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Collapse
public import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Specialize.Compile

/-! # Proofs: a ranked silent entry -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

local notation "LTm" => LetCase.LocallyNameless.Tm Empty

section Syntax

variable {Φ : Type}

theorem isVal_rename : ∀ {m k : Nat} (ρ : Fin m → Fin k) (t : LTm Φ m), isVal t = true → isVal (t.rename ρ) = true
  | _, _, _, .bv _, _ => rfl
  | _, _, _, .unit, _ => rfl
  | _, _, ρ, .pair a b, h => by
    simp only [isVal, Bool.and_eq_true] at h
    simp [LetCase.LocallyNameless.Tm.rename, isVal, isVal_rename ρ a h.1, isVal_rename ρ b h.2]
  | _, _, ρ, .inl a, h => by simp only [isVal] at h; simp [LetCase.LocallyNameless.Tm.rename, isVal, isVal_rename ρ a h]
  | _, _, ρ, .inr a, h => by simp only [isVal] at h; simp [LetCase.LocallyNameless.Tm.rename, isVal, isVal_rename ρ a h]
  | _, _, _, .fv _, h | _, _, _, .op _ _, h | _, _, _, .let₁ _ _, h | _, _, _, .let₂ _ _, h
  | _, _, _, .case _ _ _, h | _, _, _, .abort _, h => by simp [isVal] at h

theorem isVal_bsubst : ∀ {m k : Nat} (σ : Fin m → LTm Φ k) (t : LTm Φ m), isVal t = true →
    (∀ i, isVal (σ i) = true) → isVal (t.bsubst σ) = true
  | _, _, _, .bv i, _, hσ => by simpa using hσ i
  | _, _, _, .unit, _, _ => rfl
  | _, _, σ, .pair a b, h, hσ => by
    simp only [isVal, Bool.and_eq_true] at h
    simp [isVal, isVal_bsubst σ a h.1 hσ, isVal_bsubst σ b h.2 hσ]
  | _, _, σ, .inl a, h, hσ => by simp only [isVal] at h; simp [isVal, isVal_bsubst σ a h hσ]
  | _, _, σ, .inr a, h, hσ => by simp only [isVal] at h; simp [isVal, isVal_bsubst σ a h hσ]
  | _, _, _, .fv _, h, _ | _, _, _, .op _ _, h, _ | _, _, _, .let₁ _ _, h, _ | _, _, _, .let₂ _ _, h, _
  | _, _, _, .case _ _ _, h, _ | _, _, _, .abort _, h, _ => by simp [isVal] at h

theorem isVal_upSub {m k : Nat} {σ : Fin m → LTm Φ k} (hσ : ∀ i, isVal (σ i) = true) :
    ∀ i, isVal (LetCase.LocallyNameless.Tm.upSub σ i) = true := fun i => by
  refine Fin.cases rfl (fun j => ?_) i
  simp only [LetCase.LocallyNameless.Tm.upSub_succ]
  exact isVal_rename _ _ (hσ j)

theorem opFree_of_isVal : ∀ {m : Nat} (t : LTm Φ m), isVal t = true → opFree t = true
  | _, .bv _, _ => rfl
  | _, .unit, _ => rfl
  | _, .pair a b, h => by
    simp only [isVal, Bool.and_eq_true] at h
    simp [opFree, opFree_of_isVal a h.1, opFree_of_isVal b h.2]
  | _, .inl a, h => by simp only [isVal] at h; simp [opFree, opFree_of_isVal a h]
  | _, .inr a, h => by simp only [isVal] at h; simp [opFree, opFree_of_isVal a h]
  | _, .fv _, h | _, .op _ _, h | _, .let₁ _ _, h | _, .let₂ _ _, h | _, .case _ _ _, h | _, .abort _, h => by
    simp [isVal] at h

variable {n exits : Nat}

theorem valCode_bsubst : ∀ {m k : Nat} (σ : Fin m → LTm Φ k) (f : Flat Φ (n + exits) m),
    Flat.valCode f = true → (∀ i, isVal (σ i) = true) → Flat.valCode (f.bsubst σ) = true
  | _, _, σ, .br _ a, h, hσ => isVal_bsubst σ a h hσ
  | _, _, σ, .let₁ a k, h, hσ => by
    simp only [Flat.valCode, Bool.and_eq_true] at h
    simp [Flat.bsubst, Flat.valCode, isVal_bsubst σ a h.1 hσ, valCode_bsubst _ k h.2 (isVal_upSub hσ)]
  | _, _, σ, .let₂ a k, h, hσ => by
    simp only [Flat.valCode, Bool.and_eq_true] at h
    simp [Flat.bsubst, Flat.valCode, isVal_bsubst σ a h.1 hσ,
      valCode_bsubst _ k h.2 (isVal_upSub (isVal_upSub hσ))]
  | _, _, σ, .case e l r, h, hσ => by
    simp only [Flat.valCode, Bool.and_eq_true] at h
    simp [Flat.bsubst, Flat.valCode, isVal_bsubst σ e h.1.1 hσ, valCode_bsubst _ l h.1.2 (isVal_upSub hσ),
      valCode_bsubst _ r h.2 (isVal_upSub hσ)]

theorem rowsOnly_bsubst : ∀ {m k : Nat} (σ : Fin m → LTm Φ k) (f : Flat Φ (n + exits) m),
    Flat.rowsOnly (f.bsubst σ) = Flat.rowsOnly f
  | _, _, _, .br _ _ => rfl
  | _, _, σ, .let₁ a k => rowsOnly_bsubst _ k
  | _, _, σ, .let₂ a k => rowsOnly_bsubst _ k
  | _, _, σ, .case e l r => by simp [Flat.bsubst, Flat.rowsOnly, rowsOnly_bsubst _ l, rowsOnly_bsubst _ r]

theorem size_bsubst : ∀ {m k : Nat} (σ : Fin m → LTm Φ k) (f : Flat Φ (n + exits) m),
    Flat.size (f.bsubst σ) = Flat.size f
  | _, _, _, .br _ _ => rfl
  | _, _, σ, .let₁ a k => by simp [Flat.bsubst, Flat.size, size_bsubst _ k]
  | _, _, σ, .let₂ a k => by simp [Flat.bsubst, Flat.size, size_bsubst _ k]
  | _, _, σ, .case e l r => by simp [Flat.bsubst, Flat.size, size_bsubst _ l, size_bsubst _ r]

theorem valCode_inlineRow (j : Fin n) (K : Flat Φ (n + exits) 1) (hK : Flat.valCode K = true) :
    ∀ {m : Nat} (f : Flat Φ (n + exits) m), Flat.valCode f = true → Flat.valCode (Flat.inlineRow j K f) = true
  | _, .br i a, h => by
    simp only [Flat.inlineRow]
    split
    · simp only [Flat.valCode] at h
      simp only [Flat.valCode, Bool.and_eq_true]
      exact ⟨h, valCode_bsubst _ K hK (fun _ => rfl)⟩
    · exact h
  | _, .let₁ a k, h => by
    simp only [Flat.valCode, Bool.and_eq_true] at h
    simp [Flat.inlineRow, Flat.valCode, h.1, valCode_inlineRow j K hK k h.2]
  | _, .let₂ a k, h => by
    simp only [Flat.valCode, Bool.and_eq_true] at h
    simp [Flat.inlineRow, Flat.valCode, h.1, valCode_inlineRow j K hK k h.2]
  | _, .case e l r, h => by
    simp only [Flat.valCode, Bool.and_eq_true] at h
    simp [Flat.inlineRow, Flat.valCode, h.1.1, valCode_inlineRow j K hK l h.1.2, valCode_inlineRow j K hK r h.2]

theorem rowsOnly_inlineRow (j : Fin n) (K : Flat Φ (n + exits) 1) (hK : Flat.rowsOnly K = true) :
    ∀ {m : Nat} (f : Flat Φ (n + exits) m), Flat.rowsOnly f = true → Flat.rowsOnly (Flat.inlineRow j K f) = true
  | _, .br i a, h => by
    simp only [Flat.inlineRow]
    split
    · simp [Flat.rowsOnly, rowsOnly_bsubst, hK]
    · exact h
  | _, .let₁ a k, h => rowsOnly_inlineRow j K hK k h
  | _, .let₂ a k, h => rowsOnly_inlineRow j K hK k h
  | _, .case e l r, h => by
    simp only [Flat.rowsOnly, Bool.and_eq_true] at h
    simp [Flat.inlineRow, Flat.rowsOnly, rowsOnly_inlineRow j K hK l h.1, rowsOnly_inlineRow j K hK r h.2]

/-- A substitution that is the identity on variables changes nothing. -/
theorem bsubst_idLike : ∀ {m : Nat} (σ : Fin m → LTm Φ m), (∀ i, σ i = .bv i) → ∀ t : LTm Φ m,
    t.bsubst σ = t := by
  intro m σ hσ t
  induction t with
  | fv x => rfl
  | bv i => simpa using hσ i
  | unit => rfl
  | op f a ih => simp [ih σ hσ]
  | inl a ih => simp [ih σ hσ]
  | inr a ih => simp [ih σ hσ]
  | abort a ih => simp [ih σ hσ]
  | pair a b iha ihb => simp [iha σ hσ, ihb σ hσ]
  | let₁ a b iha ihb =>
    simp only [LetCase.LocallyNameless.Tm.bsubst_let₁, iha σ hσ]
    rw [ihb _ (fun i => Fin.cases (by simp) (fun j => by simp [hσ j, LetCase.LocallyNameless.Tm.lift]) i)]
  | let₂ a b iha ihb =>
    simp only [LetCase.LocallyNameless.Tm.bsubst_let₂, iha σ hσ]
    rw [ihb (LetCase.LocallyNameless.Tm.upSub (LetCase.LocallyNameless.Tm.upSub σ)) (fun i => Fin.cases rfl
      (fun j => Fin.cases rfl (fun k => by simp [hσ k, LetCase.LocallyNameless.Tm.lift]) j) i)]
  | case e l r ihe ihl ihr =>
    simp only [LetCase.LocallyNameless.Tm.bsubst_case, ihe σ hσ]
    rw [ihl _ (fun i => Fin.cases (by simp) (fun j => by simp [hσ j, LetCase.LocallyNameless.Tm.lift]) i),
      ihr _ (fun i => Fin.cases (by simp) (fun j => by simp [hσ j, LetCase.LocallyNameless.Tm.lift]) i)]

/-- Instantiating a lifted closed term. -/
theorem bsubst_lift_closed (a : LTm Φ 0) (t : LTm Φ 0) : (t.lift).bsubst (fun _ => a) = t := by
  rw [LetCase.LocallyNameless.Tm.lift, LetCase.LocallyNameless.Tm.bsubst_rename]
  exact bsubst_idLike _ (fun i => i.elim0) t

private theorem upSub_comp' {m k l : Nat} (σ : Fin m → LTm Φ k) (θ : Fin k → LTm Φ l) :
    (fun i => (LetCase.LocallyNameless.Tm.upSub σ i).bsubst (LetCase.LocallyNameless.Tm.upSub θ)) = LetCase.LocallyNameless.Tm.upSub (fun i => (σ i).bsubst θ) := by
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  exact LetCase.LocallyNameless.Tm.bsubst_lift θ (σ j)

/-- **Substitutions on flat code compose.** -/
theorem Flat.bsubst_comp : ∀ {m k l : Nat} (σ : Fin m → LTm Φ k) (θ : Fin k → LTm Φ l)
    (f : Flat Φ (n + exits) m), (f.bsubst σ).bsubst θ = f.bsubst (fun i => (σ i).bsubst θ)
  | _, _, _, σ, θ, .br i a => by simp [Flat.bsubst, LetCase.LocallyNameless.Tm.bsubst_comp]
  | _, _, _, σ, θ, .let₁ a k => by
    simp only [Flat.bsubst, LetCase.LocallyNameless.Tm.bsubst_comp, Flat.bsubst_comp _ _ k, upSub_comp']
  | _, _, _, σ, θ, .let₂ a k => by
    simp only [Flat.bsubst, LetCase.LocallyNameless.Tm.bsubst_comp, Flat.bsubst_comp _ _ k, upSub_comp']
  | _, _, _, σ, θ, .case e l r => by
    simp only [Flat.bsubst, LetCase.LocallyNameless.Tm.bsubst_comp, Flat.bsubst_comp _ _ l, Flat.bsubst_comp _ _ r, upSub_comp']

end Syntax

section Norm

open SSA.FiniteSum (append)
open LetIter.LocallyNameless renaming Tm → ITm
open LetIter.LocallyNameless (HasType Equiv)
open LetCase.LocallyNameless (Derivation DerivSubst)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {n exits : Nat} {R : Fin n → Ty α}
  {D : Fin exits → Ty α}

local notation "Γ₀" => (Ctx.nil : Ctx Empty (Ty α))
local notation "LDer" => LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α))

/-- The two-slot substitution `(x, y)`: slot 0 is `y`, slot 1 is `x`. -/
def pairσ (x y : LTm Φ 0) : Fin 2 → LTm Φ 0 := fun j => match j with
  | ⟨0, _⟩ => y
  | ⟨1, _⟩ => x

def pairDS {A B : Ty α} {x y : LTm Φ 0} (dx : LDer BoundCtx.nil x A) (dy : LDer BoundCtx.nil y B) :
    DerivSubst (Γ := Γ₀) (((BoundCtx.nil : BoundCtx (Ty α) 0).snoc A).snoc B) BoundCtx.nil (pairσ x y) :=
  fun j => match j with
    | ⟨0, _⟩ => dy
    | ⟨1, _⟩ => dx

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem instantiate_flatTm (a : LTm Φ 0) (k : Flat Φ (n + exits) 1) :
    ITm.instantiate (flatTm k) (Morphism.CaseIter.embed a) = flatTm (k.bsubst fun _ => a) := by
  rw [← flatTm_bsubst]
  unfold ITm.instantiate
  congr 1
  funext i
  exact Fin.cases rfl (fun j => j.elim0) i

/-- **`let` on a closed pure operand, on flat code.** -/
theorem flat_letBeta {A T : Ty α} {a : LTm Φ 0} {k : Flat Φ (n + exits) 1} (hpa : opFree a = true)
    (ha : HasType Φ Γ₀ BoundCtx.nil (Morphism.CaseIter.embed a) A)
    (hk : HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc A) (flatTm k) T) :
    Equiv pe Γ₀ BoundCtx.nil (flatTm (.let₁ a k)) (flatTm (k.bsubst fun _ => a)) T := by
  have e := Equiv.letBeta (pureEff := pe) (pure_embed a hpa) ha hk
  rw [instantiate_flatTm] at e
  exact e

/-- **Pair beta on flat code.** -/
theorem flat_pairBeta {A B : Ty α} {x y : LTm Φ 0} {k : Flat Φ (n + exits) 2} (hx : opFree x = true)
    (hy : opFree y = true) (dx : LDer BoundCtx.nil x A) (dy : LDer BoundCtx.nil y B)
    (wk : Body Φ (append R D) (((BoundCtx.nil : BoundCtx (Ty α) 0).snoc A).snoc B) k) :
    Equiv pe Γ₀ BoundCtx.nil (flatTm (.let₂ (.pair x y) k)) (flatTm (k.bsubst (pairσ x y))) (flatTy R D) := by
  have hX := Morphism.CaseIter.embed_hasType dx.toHasType
  have hY := Morphism.CaseIter.embed_hasType dy.toHasType
  have e1 := Equiv.pairBeta (pureEff := pe) hX hY (flatTm_hasType' wk)
  have h1 : (ITm.let₁ (Morphism.CaseIter.embed x) (ITm.let₁ (ITm.lift (Morphism.CaseIter.embed y)) (flatTm k)) :
      ITm Empty Φ 0) = flatTm (.let₁ x (.let₁ y.lift k)) := by
    simp [flatTm, Morphism.CaseIter.embed_lift]
  rw [h1] at e1
  have hk1 : HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc A) (flatTm (.let₁ y.lift k)) (flatTy R D) := by
    have := HasType.let₁ hY.lift (flatTm_hasType' wk)
    simpa [flatTm, Morphism.CaseIter.embed_lift] using this
  have e2 := flat_letBeta (pe := pe) hx hX hk1
  have h2 : (Flat.let₁ y.lift k).bsubst (fun _ => x) = Flat.let₁ y (k.bsubst (LetCase.LocallyNameless.Tm.upSub fun _ => x)) := by
    simp only [Flat.bsubst, bsubst_lift_closed]
  rw [h2] at e2
  have e3 := flat_letBeta (pe := pe) hy hY (flatTm_hasType' (Body.bsubst ((argDS dx).up B) wk))
  have h3 : (k.bsubst (LetCase.LocallyNameless.Tm.upSub fun _ => x)).bsubst (fun _ => y) = k.bsubst (pairσ x y) := by
    rw [Flat.bsubst_comp]
    congr 1
    funext j
    match j with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => exact bsubst_lift_closed y x
  rw [h3] at e3
  exact e1.trans (e2.trans e3)

/-- **Case beta on flat code.** -/
theorem flat_caseBetaL {A B : Ty α} {v : LTm Φ 0} {l r : Flat Φ (n + exits) 1} (hv : opFree v = true)
    (dv : LDer BoundCtx.nil v A) (wl : Body Φ (append R D) ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc A) l)
    (wr : Body Φ (append R D) ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc B) r) :
    Equiv pe Γ₀ BoundCtx.nil (flatTm (.case (.inl v) l r)) (flatTm (l.bsubst fun _ => v)) (flatTy R D) := by
  have hV := Morphism.CaseIter.embed_hasType dv.toHasType
  have e1 := Equiv.caseBetaL (pureEff := pe) hV (flatTm_hasType' wl) (flatTm_hasType' wr)
  exact e1.trans (flat_letBeta (pe := pe) hv hV (flatTm_hasType' wl))

theorem flat_caseBetaR {A B : Ty α} {v : LTm Φ 0} {l r : Flat Φ (n + exits) 1} (hv : opFree v = true)
    (dv : LDer BoundCtx.nil v B) (wl : Body Φ (append R D) ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc A) l)
    (wr : Body Φ (append R D) ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc B) r) :
    Equiv pe Γ₀ BoundCtx.nil (flatTm (.case (.inr v) l r)) (flatTm (r.bsubst fun _ => v)) (flatTy R D) := by
  have hV := Morphism.CaseIter.embed_hasType dv.toHasType
  have e1 := Equiv.caseBetaR (pureEff := pe) hV (flatTm_hasType' wl) (flatTm_hasType' wr)
  exact e1.trans (flat_letBeta (pe := pe) hv hV (flatTm_hasType' wr))

/-- **The entry normalizer.** A closed, typed, value-code, rows-only flat code
is derivably one jump `br i v` to a row `i` of its targets, with a typed
constructor value `v`. -/
theorem entry_norm : ∀ (s : Nat) {f : Flat Φ (n + exits) 0} (_w : Body Φ (append R D) BoundCtx.nil f),
    Flat.size f ≤ s → Flat.valCode f = true → Flat.rowsOnly f = true →
    ∃ (i : Fin n) (v : LTm Φ 0), isVal v = true ∧ Nonempty (LDer BoundCtx.nil v (R i)) ∧ i ∈ targets f ∧
      Equiv pe Γ₀ BoundCtx.nil (flatTm f) (flatTm (.br (Fin.castAdd exits i) v)) (flatTy R D)
  | _, _, .br i a, _, hv, hr => by
    have hi : i.val < n := by simpa [Flat.rowsOnly] using hr
    obtain ⟨i', rfl⟩ : ∃ i' : Fin n, i = Fin.castAdd exits i' := ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
    refine ⟨i', a.1, hv, ⟨castLD (SSA.FiniteSum.append_left R D i') a.2⟩, by simp [targets], ?_⟩
    exact .refl (flatTm_hasType' (Body.br _ a))
  | 0, _, .let₁ _ _, hs, _, _ | 0, _, .let₂ _ _, hs, _, _ | 0, _, .case _ _ _, hs, _, _ => by
    simp [Flat.size] at hs
  | s + 1, _, .let₁ a tail, hs, hv, hr => by
    simp only [Flat.valCode, Bool.and_eq_true] at hv
    simp only [Flat.size] at hs
    have hva : opFree a.1 = true := opFree_of_isVal _ hv.1
    obtain ⟨i, v, hvv, hdv, hti, e⟩ := entry_norm s (tail.bsubst (argDS a.2)) (by rw [size_bsubst]; omega)
      (valCode_bsubst _ _ hv.2 (fun _ => hv.1)) (by rw [rowsOnly_bsubst]; exact hr)
    refine ⟨i, v, hvv, hdv, by rw [targets_bsubst'] at hti; exact hti, ?_⟩
    exact (flat_letBeta (pe := pe) hva (Morphism.CaseIter.embed_hasType a.2.toHasType)
      (flatTm_hasType' tail)).trans e
  | s + 1, _, .let₂ a tail, hs, hv, hr => by
    simp only [Flat.valCode, Bool.and_eq_true] at hv
    simp only [Flat.size] at hs
    obtain ⟨a, da⟩ := a
    match a, da, hv with
    | .pair x y, .pair dx dy, hv =>
      simp only [isVal, Bool.and_eq_true] at hv
      obtain ⟨i, v, hvv, hdv, hti, e⟩ := entry_norm s (tail.bsubst (pairDS dx dy)) (by rw [size_bsubst]; omega)
        (valCode_bsubst _ _ hv.2 (fun j => match j with | ⟨0, _⟩ => hv.1.2 | ⟨1, _⟩ => hv.1.1))
        (by rw [rowsOnly_bsubst]; exact hr)
      refine ⟨i, v, hvv, hdv, by rw [targets_bsubst'] at hti; exact hti, ?_⟩
      exact (flat_pairBeta (pe := pe) (opFree_of_isVal _ hv.1.1) (opFree_of_isVal _ hv.1.2) dx dy tail).trans e
    | .bv j, _, _ => exact j.elim0
  | s + 1, _, .case e left right, hs, hv, hr => by
    simp only [Flat.valCode, Flat.rowsOnly, Bool.and_eq_true] at hv hr
    simp only [Flat.size] at hs
    obtain ⟨e, de⟩ := e
    match e, de, hv with
    | .inl v, .inl dv, hv =>
      simp only [isVal] at hv
      obtain ⟨i, v', hvv, hdv, hti, e'⟩ := entry_norm s (left.bsubst (argDS dv)) (by rw [size_bsubst]; omega)
        (valCode_bsubst _ _ hv.1.2 (fun _ => hv.1.1)) (by rw [rowsOnly_bsubst]; exact hr.1)
      refine ⟨i, v', hvv, hdv, by rw [targets_bsubst'] at hti; simp [targets, hti], ?_⟩
      exact (flat_caseBetaL (pe := pe) (opFree_of_isVal _ hv.1.1) dv left right).trans e'
    | .inr v, .inr dv, hv =>
      simp only [isVal] at hv
      obtain ⟨i, v', hvv, hdv, hti, e'⟩ := entry_norm s (right.bsubst (argDS dv)) (by rw [size_bsubst]; omega)
        (valCode_bsubst _ _ hv.2 (fun _ => hv.1.1)) (by rw [rowsOnly_bsubst]; exact hr.2)
      refine ⟨i, v', hvv, hdv, by rw [targets_bsubst'] at hti; simp [targets, hti], ?_⟩
      exact (flat_caseBetaR (pe := pe) (opFree_of_isVal _ hv.1.1) dv left right).trans e'
    | .bv j, _, _ => exact j.elim0

end Norm

section EntryInv

variable {Φ : Type} {n exits : Nat} (r : Fin n → Nat) (E : Fin n → Prop)

/-- **The entry through the contraction.** Inlining rows along `js` keeps
the entry value code and rows-only, provided every row of `E` still to inline
is value code and rows-only and jumps, among the rows still to inline, only
into `E`, and the entry jumps, among the rows still to inline, only into `E`. -/
theorem entry_aux : ∀ (js : List (Fin n)) (G : FiniteCFG Φ n exits 0),
    js.Pairwise (fun a b => r b ≤ r a) →
    (∀ s ∈ js, Flat.opFree (G.block s) = true ∧ ∀ t ∈ targets (G.block s), t ∈ js → r t < r s) →
    (∀ s ∈ js, E s → Flat.valCode (G.block s) = true ∧ Flat.rowsOnly (G.block s) = true ∧
      ∀ t ∈ targets (G.block s), t ∈ js → E t) →
    Flat.valCode G.entry = true → Flat.rowsOnly G.entry = true → (∀ t ∈ targets G.entry, t ∈ js → E t) →
    Flat.valCode (G.inlineRowsAll js).entry = true ∧ Flat.rowsOnly (G.inlineRowsAll js).entry = true
  | [], _, _, _, _, hv, hr, _ => ⟨hv, hr⟩
  | j :: js, G, hsort, hrow, hE, hv, hr, ht => by
    have hsort' := List.pairwise_cons.mp hsort
    have hkeep : ∀ s ∈ js, (G.inlineRowAll j).block s = G.block s := fun s hs => by
      have hj : j ∉ targets (G.block s) := fun h =>
        Nat.lt_irrefl (r j) (Nat.lt_of_lt_of_le ((hrow s (List.mem_cons_of_mem j hs)).2 j h List.mem_cons_self)
          (hsort'.1 s hs))
      exact inlineRow_noTarget' j _ _ hj
    have hjs : ∀ t, t ∈ js → t ∈ j :: js := fun t h => List.mem_cons_of_mem j h
    refine entry_aux js (G.inlineRowAll j) hsort'.2
      (fun s hs => by
        rw [hkeep s hs]
        exact ⟨(hrow s (hjs s hs)).1, fun t ht htj => (hrow s (hjs s hs)).2 t ht (hjs t htj)⟩)
      (fun s hs hEs => by
        rw [hkeep s hs]
        obtain ⟨h1, h2, h3⟩ := hE s (hjs s hs) hEs
        exact ⟨h1, h2, fun t ht htj => h3 t ht (hjs t htj)⟩) ?_ ?_ ?_
    all_goals by_cases hje : j ∈ targets G.entry
    · obtain ⟨h1, -, -⟩ := hE j List.mem_cons_self (ht j hje List.mem_cons_self)
      exact valCode_inlineRow j _ h1 _ hv
    · show Flat.valCode (Flat.inlineRow j (G.block j) G.entry) = true
      rw [inlineRow_noTarget' j _ _ hje]
      exact hv
    · obtain ⟨-, h2, -⟩ := hE j List.mem_cons_self (ht j hje List.mem_cons_self)
      exact rowsOnly_inlineRow j _ h2 _ hr
    · show Flat.rowsOnly (Flat.inlineRow j (G.block j) G.entry) = true
      rw [inlineRow_noTarget' j _ _ hje]
      exact hr
    · intro t htg htj
      rcases targets_inlineRow' j (G.block j) G.entry t htg with h | h
      · exact ht t h.1 (hjs t htj)
      · obtain ⟨-, -, h3⟩ := hE j List.mem_cons_self (ht j hje List.mem_cons_self)
        exact h3 t h (hjs t htj)
    · intro t htg htj
      have : (G.inlineRowAll j).entry = G.entry := inlineRow_noTarget' j _ _ hje
      rw [this] at htg
      exact ht t htg (hjs t htj)

end EntryInv

section Cert

open SSA.FiniteSum (append)
open LambdaSSA.Region (packedExitType)
open LetIter.LocallyNameless renaming Tm → ITm
open LetIter.LocallyNameless (HasType Equiv Pure AbortEquiv)
open LetCase.Structural.Finite.Stop.PureAtom (CVal Choice ChoiceTotal choiceModel mrun)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {n exits : Nat} {D : Fin exits → Ty α}
  {R R₂ : Fin n → Ty α}

local notation "Γ₀" => (Ctx.nil : Ctx Empty (Ty α))
local notation "LDer" => LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α))
local notation "PB" => packedExitType (List.ofFn D)

/-- **Replacing the entry by a derivably equal one.** -/
theorem entry_equiv {G : FiniteCFG Φ n exits 0} (w : Witness G BoundCtx.nil R D) (e' : Flat Φ (n + exits) 0)
    (h : Equiv pe Γ₀ BoundCtx.nil (flatTm G.entry) (flatTm e') (flatTy R D)) :
    Equiv pe Γ₀ BoundCtx.nil (graphTm G R) (graphTm ⟨e', G.block⟩ R) PB := by
  have hB := fun k => flatTm_hasType' (w.block k)
  rw [graphTm_loopK, graphTm_loopK]
  exact .case (A := PB) (B := packedExitType (List.ofFn R)) h
    (.refl (.bv (ι := 0) : HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc PB) (.bv 0) PB))
    (.refl (loopK_hasType _ hB))

/-- **The closed certificate after contraction, with a silent entry.** The
entry is operation-free value code that jumps only to rows. It reaches silent
rows only through `E`, a set of silent rows that are value code, jump only to
rows, and reach silent rows only inside `E`. After the ranked contraction the
entry is normalized to one jump to a visible row; then the graph is pruned
and reparameterized as in #8332. -/
theorem silent_cert_entry [DecidableEq α] (hvis : ∀ f : Φ, ¬ IsPure pe f) {G : FiniteCFG Φ n exits 0}
    (ws : Witness G BoundCtx.nil R D) (r : Fin n → Nat) (hGr : SilentRank G r)
    (hGrow : ∀ k, Flat.opFree (G.block k) = true ∨ prefixOneRequest (G.block k) = true)
    (E : Fin n → Prop)
    (hEs : ∀ s, E s → Flat.opFree (G.block s) = true ∧ Flat.valCode (G.block s) = true ∧
      Flat.rowsOnly (G.block s) = true ∧ ∀ t ∈ targets (G.block s), Flat.opFree (G.block t) = true → E t)
    (hEv : Flat.valCode G.entry = true) (hEr : Flat.rowsOnly G.entry = true)
    (hEt : ∀ t ∈ targets G.entry, Flat.opFree (G.block t) = true → E t)
    (hR₂ : ∀ j, IsEnum (R₂ j)) (enc dec : Fin n → LTm Φ 1)
    (encD : ∀ k, LDer ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R k)) (enc k) (R₂ k))
    (decD : ∀ k, LDer ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R₂ k)) (dec k) (R k))
    (hret : ∀ k, Equiv pe Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R k))
      (Morphism.CaseIter.embed (.let₁ (enc k) (atTop (dec k)))) (.bv 0) (R k))
    (henc : ∀ k, opFree (enc k) = true) (hdec : ∀ k, opFree (dec k) = true) :
    ∃ (m : Nat) (C : FiniteCFG Φ m exits 0) (RC : Fin m → Ty α) (W : Witness C BoundCtx.nil RC D)
      (iC : Fin (m + exits)) (aC : LTm Φ 0) (_ : C.entry = .br iC aC) (hiC : iC.val < m)
      (dC : LDer BoundCtx.nil aC (RC ⟨iC.val, hiC⟩)) (v : CVal α Φ (RC ⟨iC.val, hiC⟩)),
      (∀ ch, mrun (choiceModel pe ch) dC env₀ = pure v) ∧ (∀ j, IsEnum (RC j)) ∧
      (∀ j, PhaseOneStep pe (W.block j).letD) ∧ AbortEquiv pe Γ₀ BoundCtx.nil (graphTm G R) (graphTm C RC) PB := by
  obtain ⟨hns, hdead, hpreG⟩ := silent_contract r hGr hGrow
  let G1 := G.inlineRowsAll (silentOrder G r)
  let W1 := ws.inlineRowsAll (silentOrder G r)
  have E1 : Equiv pe Γ₀ BoundCtx.nil (graphTm G R) (graphTm G1 R) PB := inlineRowsAll_equiv' ws _ hns
  -- the contracted entry is value code and rows-only
  obtain ⟨hv1, hr1⟩ := entry_aux r E (silentOrder G r) G (silentOrder_sorted r)
    (fun s hs => by
      have hsil := (mem_silentOrder r).mp hs
      exact ⟨hsil, fun t ht htj => hGr s hsil t ht ((mem_silentOrder r).mp htj)⟩)
    (fun s _ hEs' => by
      obtain ⟨-, h1, h2, h3⟩ := hEs s hEs'
      exact ⟨h1, h2, fun t ht htj => h3 t ht ((mem_silentOrder r).mp htj)⟩)
    hEv hEr (fun t ht htj => hEt t ht ((mem_silentOrder r).mp htj))
  -- normalize it to one jump to a visible row
  obtain ⟨i, v, hvv, ⟨dv⟩, hti, En⟩ := entry_norm (pe := pe) _ W1.entry le_rfl hv1 hr1
  have hvi : Flat.opFree (G.block i) = false := by
    cases h : Flat.opFree (G.block i) with
    | false => rfl
    | true => exact absurd hti ((hdead i h).1)
  let G2 : FiniteCFG Φ n exits 0 := ⟨.br (Fin.castAdd exits i) v, G1.block⟩
  let W2 : Witness G2 BoundCtx.nil R D :=
    { entry := Body.br (Fin.castAdd exits i) ⟨v, castLD (SSA.FiniteSum.append_left R D i).symm dv⟩
      block := W1.block }
  have E2 : Equiv pe Γ₀ BoundCtx.nil (graphTm G1 R) (graphTm G2 R) PB := entry_equiv W1 _ En
  -- prune the silent rows and reparameterize, as in #8332
  let keep : Fin n → Bool := fun k => !Flat.opFree (G.block k)
  have hE : ∀ t ∈ targets G2.entry, keep t = true := fun t ht => by
    have := targets_br_eq (a := v) (show (Fin.castAdd exits i).val < n from i.isLt) ht
    rw [show (⟨(Fin.castAdd exits i).val, i.isLt⟩ : Fin n) = i from Fin.ext rfl] at this
    subst this
    simp [keep, hvi]
  have hB : ∀ k, ∀ t ∈ targets (G2.block (keptEmb keep k)), keep t = true := fun k t ht => by
    have hk : Flat.opFree (G.block (keptEmb keep k)) = false := by
      have := keep_keptEmb keep k
      simpa [keep] using this
    cases htk : Flat.opFree (G.block t) with
    | false => simp [keep, htk]
    | true => exact absurd ht ((hdead t htk).2 _ hk)
  let P := G2.prune keep hE hB
  let WP := W2.prune keep hE hB
  have E3 : Equiv pe Γ₀ BoundCtx.nil (graphTm G2 R) (graphTm P fun k => R (keptEmb keep k)) PB :=
    prune_equiv' W2 keep hE hB
  have hiv : keep i = true := by simp [keep, hvi]
  let iP : Fin ((keptRows keep).length + exits) := Fin.castAdd exits (keptIdx keep i hiv)
  have hPe : P.entry = .br iP v := restrictFlat_local' keep G2.entry (t := i) rfl hE hiv
  have hiP : iP.val < (keptRows keep).length := (keptIdx keep i hiv).isLt
  have hRP : R (keptEmb keep ⟨iP.val, hiP⟩) = R i := by
    show R (keptEmb keep (keptIdx keep i hiv)) = _
    rw [keptEmb_keptIdx]
  have daP : LDer BoundCtx.nil v (R (keptEmb keep ⟨iP.val, hiP⟩)) := hRP ▸ dv
  have hPpre : ∀ k, prefixOneRequest (P.block k) = true := fun k => by
    have hk : Flat.opFree (G.block (keptEmb keep k)) = false := by
      have := keep_keptEmb keep k
      simpa [keep] using this
    exact prefix_restrictFlat keep _ (hB k) (hpreG _ hk)
  have hfa : opFree v = true := opFree_of_isVal _ hvv
  let encP := fun k => enc (keptEmb keep k)
  let decP := fun k => dec (keptEmb keep k)
  let encDP := fun k => encD (keptEmb keep k)
  let decDP := fun k => decD (keptEmb keep k)
  let C := reparamGraph P encP decP iP hiP v
  let W := WP.reparamG encP decP encDP decDP iP hiP daP
  have E4 := (reparam_equiv encP decP encDP decDP (fun k => hret (keptEmb keep k)) WP (fun k => henc _)).trans
    (reparamG_equiv encP decP encDP decDP WP hPe hiP hfa daP)
  have hbe : opFree ((encP ⟨iP.val, hiP⟩).bsubst fun _ => v) = true :=
    opFree_bsubst' (fun _ => hfa) _ (henc _)
  have dE := (encDP ⟨iP.val, hiP⟩).bsubst (argDS daP)
  obtain ⟨cv, hcv⟩ := mrun_opFree' dE hbe env₀
  exact ⟨_, C, fun k => R₂ (keptEmb keep k), W, iP, _, rfl, hiP, dE, cv, fun ch => hcv _, fun j => hR₂ _,
    fun j => W.block_phaseOneStep_prefix hvis j (prefixOneRequest_reparam_block _ encP decP (fun k => henc _)
      (fun k => hdec _) hPpre j),
    .equiv (E1.trans (E2.trans (E3.trans E4)))⟩

end Cert

section Open

open LetIter.LocallyNameless renaming Tm → ITm
open LetIter.LocallyNameless (HasType Equiv Pure AbortEquiv)
open LambdaSSA.Semantics.Interaction (Event region)
open LambdaSSA.Region (packedExitType packedExitValue)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Elgot.ITree (Tree)
open LetCase.Structural.Finite.Stop.PureAtom (CVal Choice ChoiceTotal choiceModel mrun)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom obs choicePrimitive encEnv)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {n exits : Nat} {D : Fin exits → Ty α}

local notation "Γ₀" => (Ctx.nil : Ctx Empty (Ty α))
local notation "LDer" => LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α))
local notation "PB" => packedExitType (List.ofFn D)
local notation "RT" => Tree (Event Φ (RAtom α Φ)) (_root_.Silmaril.Isotope.Value (RAtom α Φ))

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem isVal_valTm {m : Nat} : ∀ (A : Ty α) (v : CVal α Φ A), isVal (valTm (Φ := Φ) (n := m) A v) = true
  | .unit, _ => rfl
  | .coprod A _, .inl v => isVal_valTm A v
  | .coprod _ B, .inr v => isVal_valTm B v
  | .empty, v => v.elim
  | .base _, _ => rfl
  | .product _ _, _ => rfl

variable [DecidableEq α] {c n' : Nat} {g : FiniteCFG Φ n exits c} {g' : FiniteCFG Φ n' exits c}
  {β : BoundCtx (Ty α) c} {R R₂ : Fin n → Ty α} {R' R₂' : Fin n' → Ty α}

omit [DecidableEq α] [HasEff Φ ε] in
/-- Specialization keeps the entry certificate. -/
theorem entry_spec {σ : Fin c → LTm Φ 0} (hσ : ∀ j, opFree (σ j) = true) (hσv : ∀ j, isVal (σ j) = true)
    (hrow : ∀ k, Flat.opFree (g.block k) = true ∨ prefixOneRequest (g.block k) = true) (E : Fin n → Prop)
    (hEs : ∀ s, E s → Flat.opFree (g.block s) = true ∧ Flat.valCode (g.block s) = true ∧
      Flat.rowsOnly (g.block s) = true ∧ ∀ t ∈ targets (g.block s), Flat.opFree (g.block t) = true → E t)
    (hEv : Flat.valCode g.entry = true) (hEr : Flat.rowsOnly g.entry = true)
    (hEt : ∀ t ∈ targets g.entry, Flat.opFree (g.block t) = true → E t) :
    (∀ s, E s → Flat.opFree ((g.bsubst σ).block s) = true ∧ Flat.valCode ((g.bsubst σ).block s) = true ∧
      Flat.rowsOnly ((g.bsubst σ).block s) = true ∧
      ∀ t ∈ targets ((g.bsubst σ).block s), Flat.opFree ((g.bsubst σ).block t) = true → E t) ∧
    Flat.valCode (g.bsubst σ).entry = true ∧ Flat.rowsOnly (g.bsubst σ).entry = true ∧
    ∀ t ∈ targets (g.bsubst σ).entry, Flat.opFree ((g.bsubst σ).block t) = true → E t := by
  refine ⟨fun s hs => ?_, valCode_bsubst _ _ hEv hσv, by simp [FiniteCFG.bsubst, rowsOnly_bsubst, hEr],
    fun t ht htf => ?_⟩
  · obtain ⟨h0, h1, h2, h3⟩ := hEs s hs
    refine ⟨by rw [opFree_spec hσ hrow]; exact h0, valCode_bsubst _ _ h1 (isVal_upSub hσv),
      by simp [FiniteCFG.bsubst, rowsOnly_bsubst, h2], fun t ht htf => ?_⟩
    simp only [FiniteCFG.bsubst, targets_bsubst'] at ht
    rw [opFree_spec hσ hrow] at htf
    exact h3 t ht htf
  · simp only [FiniteCFG.bsubst, targets_bsubst'] at ht
    rw [opFree_spec hσ hrow] at htf
    exact hEt t ht htf

/-- **The open converse with a ranked silent entry.** -/
theorem Witness.regionValidity_iff_obs_reparam_silentEntry_proof (hvis : ∀ f : Φ, ¬ IsPure pe f)
    (w : Witness g β R D) (w' : Witness g' β R' D)
    (hg : Region.HasType β.toList g.erase (List.ofFn D)) (hg' : Region.HasType β.toList g'.erase (List.ofFn D))
    (hβ : ∀ i, IsEnum (β.get i)) (hR₂ : ∀ j, IsEnum (R₂ j)) (hR₂' : ∀ j, IsEnum (R₂' j))
    (enc dec : Fin n → LTm Φ 1)
    (encD : ∀ k, LDer ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R k)) (enc k) (R₂ k))
    (decD : ∀ k, LDer ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R₂ k)) (dec k) (R k))
    (hret : ∀ k, Equiv pe Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R k))
      (Morphism.CaseIter.embed (.let₁ (enc k) (atTop (dec k)))) (.bv 0) (R k))
    (henc : ∀ k, opFree (enc k) = true) (hdec : ∀ k, opFree (dec k) = true)
    (enc' dec' : Fin n' → LTm Φ 1)
    (encD' : ∀ k, LDer ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R' k)) (enc' k) (R₂' k))
    (decD' : ∀ k, LDer ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R₂' k)) (dec' k) (R' k))
    (hret' : ∀ k, Equiv pe Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R' k))
      (Morphism.CaseIter.embed (.let₁ (enc' k) (atTop (dec' k)))) (.bv 0) (R' k))
    (henc' : ∀ k, opFree (enc' k) = true) (hdec' : ∀ k, opFree (dec' k) = true)
    (r : Fin n → Nat) (hrow : ∀ k, Flat.opFree (g.block k) = true ∨ prefixOneRequest (g.block k) = true)
    (hrank : ∀ j, Flat.opFree (g.block j) = true → ∀ t ∈ targets (g.block j), Flat.opFree (g.block t) = true →
      r t < r j)
    (r' : Fin n' → Nat) (hrow' : ∀ k, Flat.opFree (g'.block k) = true ∨ prefixOneRequest (g'.block k) = true)
    (hrank' : ∀ j, Flat.opFree (g'.block j) = true → ∀ t ∈ targets (g'.block j), Flat.opFree (g'.block t) = true →
      r' t < r' j)
    (E : Fin n → Prop)
    (hEs : ∀ s, E s → Flat.opFree (g.block s) = true ∧ Flat.valCode (g.block s) = true ∧
      Flat.rowsOnly (g.block s) = true ∧ ∀ t ∈ targets (g.block s), Flat.opFree (g.block t) = true → E t)
    (hEv : Flat.valCode g.entry = true) (hEr : Flat.rowsOnly g.entry = true)
    (hEt : ∀ t ∈ targets g.entry, Flat.opFree (g.block t) = true → E t)
    (E' : Fin n' → Prop)
    (hEs' : ∀ s, E' s → Flat.opFree (g'.block s) = true ∧ Flat.valCode (g'.block s) = true ∧
      Flat.rowsOnly (g'.block s) = true ∧ ∀ t ∈ targets (g'.block s), Flat.opFree (g'.block t) = true → E' t)
    (hEv' : Flat.valCode g'.entry = true) (hEr' : Flat.rowsOnly g'.entry = true)
    (hEt' : ∀ t ∈ targets g'.entry, Flat.opFree (g'.block t) = true → E' t) :
    RepairedRegionValidity pe hg hg' ↔ ∀ ch, ChoiceTotal pe ch → ∀ ρ : BoundEnv (CVal α Φ) β,
      obs PB ((region (choicePrimitive pe ch) (encEnv ρ) g.erase >>= fun out =>
          pure (packedExitValue out.1 out.2) : RT)) =
        obs PB ((region (choicePrimitive pe ch) (encEnv ρ) g'.erase >>= fun out =>
          pure (packedExitValue out.1 out.2) : RT)) := by
  constructor
  · intro h ch htot ρ
    exact w.region_obs_eq_of_regionValidity htot w' hg hg' h ρ
  · intro h
    refine w.regionValidity_of_valuations w' hg hg' hβ fun ρ => ?_
    have hσ := opFree_valσ β ρ
    have hσv : ∀ j, isVal (valσ (Φ' := Φ) β ρ j) = true := fun j => isVal_valTm _ _
    obtain ⟨hGr, hGrow⟩ := silent_spec hσ r hrow hrank
    obtain ⟨hGr', hGrow'⟩ := silent_spec hσ r' hrow' hrank'
    obtain ⟨hEsρ, hEvρ, hErρ, hEtρ⟩ := entry_spec hσ hσv hrow E hEs hEv hEr hEt
    obtain ⟨hEsρ', hEvρ', hErρ', hEtρ'⟩ := entry_spec hσ hσv hrow' E' hEs' hEv' hEr' hEt'
    obtain ⟨m, C, RC, W, iC, aC, hCe, hiC, dC, v, hv, hRC, hblk, A⟩ :=
      silent_cert_entry hvis (w.bsubst (valDS β hβ ρ)) r hGr hGrow E hEsρ hEvρ hErρ hEtρ hR₂ enc dec encD decD
        hret henc hdec
    obtain ⟨m', C', RC', W', iC', aC', hCe', hiC', dC', v', hv', hRC', hblk', A'⟩ :=
      silent_cert_entry hvis (w'.bsubst (valDS β hβ ρ)) r' hGr' hGrow' E' hEsρ' hEvρ' hErρ' hEtρ' hR₂' enc' dec'
        encD' decD' hret' henc' hdec'
    have hobs : ∀ ch, ChoiceTotal pe ch →
        obs PB ((region (choicePrimitive pe ch) (encEnv (env₀ : BoundEnv (CVal α Φ) BoundCtx.nil)) C.erase >>=
            fun out => pure (packedExitValue out.1 out.2) : RT)) =
          obs PB ((region (choicePrimitive pe ch) (encEnv (env₀ : BoundEnv (CVal α Φ) BoundCtx.nil)) C'.erase >>=
            fun out => pure (packedExitValue out.1 out.2) : RT)) := fun ch htot =>
      ((w.bsubst (valDS β hβ ρ)).region_obs_eq_of_abortEquiv htot W A env₀).symm.trans
        ((obs_specialize' htot w hβ ρ).trans ((h ch htot ρ).trans ((obs_specialize' htot w' hβ ρ).symm.trans
          ((w'.bsubst (valDS β hβ ρ)).region_obs_eq_of_abortEquiv htot W' A' env₀))))
    show AbortEquiv pe (Ctx.nil : Ctx Empty (Ty α)) BoundCtx.nil
      (ITm.bsubst (fun j => Morphism.CaseIter.embed (valσ β ρ j)) (graphTm g R))
      (ITm.bsubst (fun j => Morphism.CaseIter.embed (valσ β ρ j)) (graphTm g' R')) PB
    rw [graphTm_bsubst', graphTm_bsubst']
    have hC : RepairedRegionValidity pe (FiniteCFG.HasType.erase W.typed) (FiniteCFG.HasType.erase W'.typed) :=
      (Witness.regionValidity_iff_obs_oneRequest hvis W W' (FiniteCFG.HasType.erase W.typed)
        (FiniteCFG.HasType.erase W'.typed) hRC hRC' hCe hiC dC hv hCe' hiC' dC' hv' hblk hblk').mpr hobs
    exact A.trans (((W.regionValidity_iff_iterAbortEquiv pe W' (FiniteCFG.HasType.erase W.typed)
      (FiniteCFG.HasType.erase W'.typed)).mp hC).trans A'.symm)

end Open

section Contract

open LambdaSSA.Region (packedExitType)
open LetIter.LocallyNameless (Equiv)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {n exits : Nat} {D : Fin exits → Ty α}
  {R : Fin n → Ty α}

/-- **The derivable contraction with a silent entry**: the ranked contraction,
then the normalized entry, a direct jump to a visible row. -/
theorem silent_entry_contract {G : FiniteCFG Φ n exits 0} (ws : Witness G BoundCtx.nil R D) (r : Fin n → Nat)
    (hGr : SilentRank G r) (hGrow : ∀ k, Flat.opFree (G.block k) = true ∨ prefixOneRequest (G.block k) = true)
    (E : Fin n → Prop)
    (hEs : ∀ s, E s → Flat.opFree (G.block s) = true ∧ Flat.valCode (G.block s) = true ∧
      Flat.rowsOnly (G.block s) = true ∧ ∀ t ∈ targets (G.block s), Flat.opFree (G.block t) = true → E t)
    (hEv : Flat.valCode G.entry = true) (hEr : Flat.rowsOnly G.entry = true)
    (hEt : ∀ t ∈ targets G.entry, Flat.opFree (G.block t) = true → E t) :
    ∃ (i : Fin n) (v : LTm Φ 0), Flat.opFree (G.block i) = false ∧ isVal v = true ∧
      Equiv pe (Ctx.nil : Ctx Empty (Ty α)) BoundCtx.nil (graphTm G R)
        (graphTm ⟨.br (Fin.castAdd exits i) v, (G.inlineRowsAll (silentOrder G r)).block⟩ R)
        (packedExitType (List.ofFn D)) := by
  obtain ⟨hns, hdead, -⟩ := silent_contract r hGr hGrow
  obtain ⟨hv1, hr1⟩ := entry_aux r E (silentOrder G r) G (silentOrder_sorted r)
    (fun s hs => by
      have hsil := (mem_silentOrder r).mp hs
      exact ⟨hsil, fun t ht htj => hGr s hsil t ht ((mem_silentOrder r).mp htj)⟩)
    (fun s _ hEs' => by
      obtain ⟨-, h1, h2, h3⟩ := hEs s hEs'
      exact ⟨h1, h2, fun t ht htj => h3 t ht ((mem_silentOrder r).mp htj)⟩)
    hEv hEr (fun t ht htj => hEt t ht ((mem_silentOrder r).mp htj))
  let W1 := ws.inlineRowsAll (silentOrder G r)
  obtain ⟨i, v, hvv, -, hti, En⟩ := entry_norm (pe := pe) _ W1.entry le_rfl hv1 hr1
  refine ⟨i, v, ?_, hvv, (inlineRowsAll_equiv' ws _ hns).trans (entry_equiv W1 _ En)⟩
  cases h : Flat.opFree (G.block i) with
  | false => rfl
  | true => exact absurd hti ((hdead i h).1)

end Contract

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
