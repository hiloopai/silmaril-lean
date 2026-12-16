module

public import Silmaril.SSA.IndexedLambdaSSA.Semantics.Defs

/-! # Finite evaluation of indexed cases -/

public section

namespace Silmaril.Proofs.SSA.IndexedLambdaSSA

open Silmaril.SSA.IndexedLambdaSSA Silmaril.SSA.IndexedProducts
open Silmaril.Isotope

universe u v w x

variable {p : Profile} {Φ : Type u} {α : Type v} {σ : Type w} {ν : Type x} {k n : Nat}

variable {s t : σ} {v : Value α}

variable {instr : Φ → Value α → σ → Value α → σ → Prop} (f : Spelling p k)

open LambdaSSA.Semantics in
private theorem skip_payload (env : Env α) (tmp x : Value α) :
    ∀ i, extend (extend env tmp) x (DeBruijn.lift Nat.succ i) = extend env x i :=
  extend_rename (fun _ => rfl) x

section Expr

open LambdaSSA.Semantics (extend)

variable {env : LambdaSSA.Semantics.Env α}

private theorem dispatchExpr_iff {a : LambdaSSA.Tm Φ} {b : Fin k → LambdaSSA.Tm Φ} :
    LambdaSSA.Semantics.Tm.Eval instr env (Expr.dispatch a b) s v t ↔
      ∃ (i : Fin k) (x : Value α) (m : σ),
        LambdaSSA.Semantics.Tm.Eval instr env a s (variant i x) m ∧
        LambdaSSA.Semantics.Tm.Eval instr (extend env x) (b i) m v t := by
  induction k generalizing env a s with
  | zero =>
    constructor
    · intro h
      cases h
    · rintro ⟨i, _⟩
      exact i.elim0
  | succ k ih =>
    match k with
    | 0 =>
      constructor
      · intro h
        cases h with | let₁ ha hb => exact ⟨0, _, _, ha, hb⟩
      · rintro ⟨i, x, m, ha, hb⟩
        rw [Fin.eq_zero i] at hb
        exact .let₁ ha hb
    | 1 =>
      constructor
      · intro h
        cases h with
        | case_inl ha hb => exact ⟨0, _, _, ha, hb⟩
        | case_inr ha hb => exact ⟨1, _, _, ha, hb⟩
      · rintro ⟨i, x, m, ha, hb⟩
        revert ha hb
        refine Fin.cases (fun ha hb => .case_inl ha hb) (fun j => ?_) i
        rw [Fin.eq_zero j]
        exact fun ha hb => .case_inr ha hb
    | _ + 2 =>
      constructor
      · intro h
        cases h with
        | case_inl ha hb => exact ⟨0, _, _, ha, hb⟩
        | case_inr ha hb =>
          obtain ⟨j, x, m, lookup, selected⟩ := ih.mp hb
          cases lookup
          exact ⟨j.succ, x, _, ha, (LambdaSSA.Semantics.Tm.Eval.rename_iff (skip_payload env _ x)).mp selected⟩
      · rintro ⟨i, x, m, ha, hb⟩
        revert ha hb
        refine Fin.cases (fun ha hb => .case_inl ha hb) (fun j ha hb => ?_) i
        exact .case_inr ha (ih.mpr ⟨j, x, m, .var,
          (LambdaSSA.Semantics.Tm.Eval.rename_iff (skip_payload env _ x)).mpr hb⟩)

theorem matchExpr (a : Expr p Φ) (b : Fin k → Expr p Φ) :
    Expr.Eval instr env (.matchSum f a b) s v t ↔
      ∃ (i : Fin k) (x : Value α) (m : σ),
        Expr.Eval instr env a s (variant i x) m ∧
        Expr.Eval instr (extend env x) (b i) m v t :=
  dispatchExpr_iff

end Expr

section Iter

open LetIter.Semantics (extend)

variable {free : ν → Value α} {bound : Fin n → Value α}

private theorem dispatchIter_iff {a : LetIter.LocallyNameless.Tm ν Φ n}
    {b : Fin k → LetIter.LocallyNameless.Tm ν Φ (n + 1)} :
    LetIter.Semantics.Eval instr free bound (Iter.dispatch a b) s v t ↔
      ∃ (i : Fin k) (x : Value α) (m : σ),
        LetIter.Semantics.Eval instr free bound a s (variant i x) m ∧
        LetIter.Semantics.Eval instr free (extend bound x) (b i) m v t := by
  induction k generalizing n s with
  | zero =>
    constructor
    · intro h
      cases h
    · rintro ⟨i, _⟩
      exact i.elim0
  | succ k ih =>
    match k with
    | 0 =>
      constructor
      · intro h
        cases h with | let₁ ha hb => exact ⟨0, _, _, ha, hb⟩
      · rintro ⟨i, x, m, ha, hb⟩
        rw [Fin.eq_zero i] at hb
        exact .let₁ ha hb
    | 1 =>
      constructor
      · intro h
        cases h with
        | case_inl ha hb => exact ⟨0, _, _, ha, hb⟩
        | case_inr ha hb => exact ⟨1, _, _, ha, hb⟩
      · rintro ⟨i, x, m, ha, hb⟩
        revert ha hb
        refine Fin.cases (fun ha hb => .case_inl ha hb) (fun j => ?_) i
        rw [Fin.eq_zero j]
        exact fun ha hb => .case_inr ha hb
    | _ + 2 =>
      constructor
      · intro h
        cases h with
        | case_inl ha hb => exact ⟨0, _, _, ha, hb⟩
        | case_inr ha hb =>
          obtain ⟨j, x, m, lookup, selected⟩ := ih.mp hb
          cases lookup
          exact ⟨j.succ, x, _, ha, Morphism.SSAIter.eval_underBinder_iff.mp selected⟩
      · rintro ⟨i, x, m, ha, hb⟩
        revert ha hb
        refine Fin.cases (fun ha hb => .case_inl ha hb) (fun j ha hb => ?_) i
        exact .case_inr ha (ih.mpr ⟨j, x, m, .bv, Morphism.SSAIter.eval_underBinder_iff.mpr hb⟩)

theorem matchIter (a : Iter p ν Φ n) (b : Fin k → Iter p ν Φ (n + 1)) :
    Iter.Eval instr free bound (.matchSum f a b) s v t ↔
      ∃ (i : Fin k) (x : Value α) (m : σ),
        Iter.Eval instr free bound a s (variant i x) m ∧
        Iter.Eval instr free (extend bound x) (b i) m v t :=
  dispatchIter_iff

end Iter

section Region

open LambdaSSA.Semantics (extend)

variable {env : LambdaSSA.Semantics.Env α} {l : Nat}

private theorem dispatchRegion_iff {a : LambdaSSA.Tm Φ} {b : Fin k → LambdaSSA.Region Φ} :
    LambdaSSA.Semantics.Region.Eval instr env (Region.dispatch a b) s l v t ↔
      ∃ (i : Fin k) (x : Value α) (m : σ),
        LambdaSSA.Semantics.Tm.Eval instr env a s (variant i x) m ∧
        LambdaSSA.Semantics.Region.Eval instr (extend env x) (b i) m l v t := by
  induction k generalizing env a s with
  | zero =>
    constructor
    · intro h
      cases h with | cfg he _ => cases he with | br ha => cases ha
    · rintro ⟨i, _⟩
      exact i.elim0
  | succ k ih =>
    match k with
    | 0 =>
      constructor
      · intro h
        cases h with | let₁ ha hb => exact ⟨0, _, _, ha, hb⟩
      · rintro ⟨i, x, m, ha, hb⟩
        rw [Fin.eq_zero i] at hb
        exact .let₁ ha hb
    | 1 =>
      constructor
      · intro h
        cases h with
        | case_inl ha hb => exact ⟨0, _, _, ha, hb⟩
        | case_inr ha hb => exact ⟨1, _, _, ha, hb⟩
      · rintro ⟨i, x, m, ha, hb⟩
        revert ha hb
        refine Fin.cases (fun ha hb => .case_inl ha hb) (fun j => ?_) i
        rw [Fin.eq_zero j]
        exact fun ha hb => .case_inr ha hb
    | _ + 2 =>
      constructor
      · intro h
        cases h with
        | case_inl ha hb => exact ⟨0, _, _, ha, hb⟩
        | case_inr ha hb =>
          obtain ⟨j, x, m, lookup, selected⟩ := ih.mp hb
          cases lookup
          exact ⟨j.succ, x, _, ha,
            (LambdaSSA.Semantics.Region.Eval.renameVars_iff (skip_payload env _ x)).mp selected⟩
      · rintro ⟨i, x, m, ha, hb⟩
        revert ha hb
        refine Fin.cases (fun ha hb => .case_inl ha hb) (fun j ha hb => ?_) i
        exact .case_inr ha (ih.mpr ⟨j, x, m, .var,
          (LambdaSSA.Semantics.Region.Eval.renameVars_iff (skip_payload env _ x)).mpr hb⟩)

theorem matchRegion (a : Expr p Φ) (b : Fin k → Region p Φ) :
    Region.Eval instr env (.matchSum f a b) s l v t ↔
      ∃ (i : Fin k) (x : Value α) (m : σ),
        Expr.Eval instr env a s (variant i x) m ∧
        Region.Eval instr (extend env x) (b i) m l v t :=
  dispatchRegion_iff

end Region

end Silmaril.Proofs.SSA.IndexedLambdaSSA
