module

public import Silmaril.SSA.IndexedLambdaSSA.Semantics.Defs

/-! # Finite evaluation of indexed constructors -/

public section

namespace Silmaril.Proofs.SSA.IndexedLambdaSSA

open Silmaril.SSA.IndexedLambdaSSA Silmaril.SSA.IndexedProducts
open Silmaril.Isotope

universe u v w x

variable {p : Profile} {Φ : Type u} {α : Type v} {σ : Type w} {ν : Type x} {k n : Nat}

variable {s t : σ} {v : Value α}

theorem selects_pack (i : Fin k) (xs : Fin k → Value α) (v : Value α) :
    Selects i (pack xs) v ↔ xs i = v := by
  induction k with
  | zero => exact i.elim0
  | succ k ih =>
    cases k with
    | zero => rw [Fin.eq_zero i]; rfl
    | succ k =>
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [Selects, pack, fold]
      · simpa [Selects, pack, fold] using ih j (fun i => xs i.succ)

theorem variant_injective (i j : Fin k) (a b : Value α) :
    variant i a = variant j b ↔ i = j ∧ a = b := by
  induction k with
  | zero => exact i.elim0
  | succ k ih =>
    cases k with
    | zero => simp [Fin.eq_zero i, Fin.eq_zero j, variant, tag]
    | succ k =>
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · simp [variant, tag]
      · simp [variant, tag, Ne.symm (Fin.succ_ne_zero j)]
      · simp [variant, tag]
      · simpa [variant, tag] using ih i j

variable {X : Type*} (R : X → σ → Value α → σ → Prop)

private theorem tuple_eval {unit : X} {pair : X → X → X}
    (hu : ∀ s v t, R unit s v t ↔ s = t ∧ v = .unit)
    (hp : ∀ a b s v t, R (pair a b) s v t ↔
      ∃ x y m, R a s x m ∧ R b m y t ∧ v = .pair x y)
    (args : Fin k → X) :
    R (fold unit pair args) s v t ↔ ∃ xs, Sequence (fun j => R (args j)) s xs t ∧ v = pack xs := by
  induction k generalizing s v with
  | zero =>
    constructor
    · intro h
      exact ⟨Fin.elim0, (hu s v t).mp h⟩
    · rintro ⟨_, h⟩
      exact (hu s v t).mpr h
  | succ k ih =>
    cases k with
    | zero =>
      constructor
      · exact fun h => ⟨fun _ => v, ⟨t, h, rfl⟩, rfl⟩
      · rintro ⟨xs, ⟨m, h, rfl⟩, rfl⟩
        exact h
    | succ k =>
      rw [fold, hp]
      constructor
      · rintro ⟨x, y, m, hx, hy, rfl⟩
        obtain ⟨ys, hs, rfl⟩ := (ih _).mp hy
        exact ⟨Fin.cons x ys, ⟨m, hx, hs⟩, rfl⟩
      · rintro ⟨xs, ⟨m, hx, hs⟩, rfl⟩
        exact ⟨_, _, m, hx, (ih _).mpr ⟨_, hs, rfl⟩, rfl⟩

private theorem tag_eval {l r : X → X}
    (hl : ∀ a v, R (l a) s v t ↔ ∃ x, R a s x t ∧ v = .inl x)
    (hr : ∀ a v, R (r a) s v t ↔ ∃ x, R a s x t ∧ v = .inr x)
    (i : Fin k) (a : X) :
    R (tag l r i a) s v t ↔ ∃ x, R a s x t ∧ v = variant i x := by
  induction k generalizing v with
  | zero => exact i.elim0
  | succ k ih =>
    cases k with
    | zero => simp [variant, tag]
    | succ k =>
      refine Fin.cases (hl a v) (fun j => ?_) i
      simp only [tag, Fin.cases_succ, hr, ih, variant]
      constructor
      · rintro ⟨_, ⟨x, h, rfl⟩, rfl⟩
        exact ⟨x, h, rfl⟩
      · rintro ⟨x, h, rfl⟩
        exact ⟨_, ⟨x, h, rfl⟩, rfl⟩

private theorem field_eval {l r : X → X}
    (hl : ∀ a v, R (l a) s v t ↔ ∃ y, R a s (.pair v y) t)
    (hr : ∀ a v, R (r a) s v t ↔ ∃ x, R a s (.pair x v) t)
    (i : Fin k) (a : X) :
    R (field l r i a) s v t ↔ ∃ x, R a s x t ∧ Selects i x v := by
  induction k generalizing a with
  | zero => exact i.elim0
  | succ k ih =>
    cases k with
    | zero => simp [field, Selects]
    | succ k =>
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [field, Selects, Fin.cases_zero, hl]
        constructor
        · rintro ⟨y, h⟩
          exact ⟨_, h, y, rfl⟩
        · rintro ⟨_, h, y, rfl⟩
          exact ⟨y, h⟩
      · simp only [field, Selects, Fin.cases_succ, ih, hr]
        constructor
        · rintro ⟨y, ⟨x, h⟩, hy⟩
          exact ⟨_, h, x, y, rfl, hy⟩
        · rintro ⟨_, h, x, y, rfl, hy⟩
          exact ⟨y, ⟨x, h⟩, hy⟩

variable {instr : Φ → Value α → σ → Value α → σ → Prop} (f : Spelling p k)

section Expr

variable {env : LambdaSSA.Semantics.Env α}

theorem tupleExpr (args : Fin k → Expr p Φ) :
    Expr.Eval instr env (.tuple f args) s v t ↔
      ∃ xs, Sequence (fun i => Expr.Eval instr env (args i)) s xs t ∧ v = pack xs := by
  refine tuple_eval (LambdaSSA.Semantics.Tm.Eval instr env) ?_ ?_ _
  · intro s v t
    exact ⟨fun h => by cases h; exact ⟨rfl, rfl⟩, by rintro ⟨rfl, rfl⟩; exact .unit⟩
  · intro a b s v t
    constructor
    · intro h
      cases h with | pair hx hy => exact ⟨_, _, _, hx, hy, rfl⟩
    · rintro ⟨_, _, _, hx, hy, rfl⟩
      exact .pair hx hy

theorem injExpr (i : Fin k) (a : Expr p Φ) :
    Expr.Eval instr env (.inj f i a) s v t ↔
      ∃ x, Expr.Eval instr env a s x t ∧ v = variant i x := by
  refine tag_eval (LambdaSSA.Semantics.Tm.Eval instr env) ?_ ?_ i _
  · intro a v
    constructor
    · intro h
      cases h with | inl hx => exact ⟨_, hx, rfl⟩
    · rintro ⟨_, hx, rfl⟩
      exact .inl hx
  · intro a v
    constructor
    · intro h
      cases h with | inr hx => exact ⟨_, hx, rfl⟩
    · rintro ⟨_, hx, rfl⟩
      exact .inr hx

theorem getExpr (i : Fin k) (a : Expr p Φ) :
    Expr.Eval instr env (.get f i a) s v t ↔
      ∃ x, Expr.Eval instr env a s x t ∧ Selects i x v := by
  refine field_eval (LambdaSSA.Semantics.Tm.Eval instr env) ?_ ?_ i _
  all_goals
    intro a v
    constructor
    · intro h
      cases h with
      | let₂ hp hx => cases hx; exact ⟨_, hp⟩
    · rintro ⟨_, hp⟩
      exact .let₂ hp .var

end Expr

section Iter

variable {free : ν → Value α} {bound : Fin n → Value α}

theorem tupleIter (args : Fin k → Iter p ν Φ n) :
    Iter.Eval instr free bound (.tuple f args) s v t ↔
      ∃ xs, Sequence (fun i => Iter.Eval instr free bound (args i)) s xs t ∧ v = pack xs := by
  refine tuple_eval (LetIter.Semantics.Eval instr free bound) ?_ ?_ _
  · intro s v t
    exact ⟨fun h => by cases h; exact ⟨rfl, rfl⟩, by rintro ⟨rfl, rfl⟩; exact .unit⟩
  · intro a b s v t
    constructor
    · intro h
      cases h with | pair hx hy => exact ⟨_, _, _, hx, hy, rfl⟩
    · rintro ⟨_, _, _, hx, hy, rfl⟩
      exact .pair hx hy

theorem injIter (i : Fin k) (a : Iter p ν Φ n) :
    Iter.Eval instr free bound (.inj f i a) s v t ↔
      ∃ x, Iter.Eval instr free bound a s x t ∧ v = variant i x := by
  refine tag_eval (LetIter.Semantics.Eval instr free bound) ?_ ?_ i _
  · intro a v
    constructor
    · intro h
      cases h with | inl hx => exact ⟨_, hx, rfl⟩
    · rintro ⟨_, hx, rfl⟩
      exact .inl hx
  · intro a v
    constructor
    · intro h
      cases h with | inr hx => exact ⟨_, hx, rfl⟩
    · rintro ⟨_, hx, rfl⟩
      exact .inr hx

theorem getIter (i : Fin k) (a : Iter p ν Φ n) :
    Iter.Eval instr free bound (.get f i a) s v t ↔
      ∃ x, Iter.Eval instr free bound a s x t ∧ Selects i x v := by
  refine field_eval (LetIter.Semantics.Eval instr free bound) ?_ ?_ i _
  all_goals
    intro a v
    constructor
    · intro h
      cases h with
      | let₂ hp hx => cases hx; exact ⟨_, hp⟩
    · rintro ⟨_, hp⟩
      exact .let₂ hp .bv

end Iter

end Silmaril.Proofs.SSA.IndexedLambdaSSA
