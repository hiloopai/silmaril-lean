module

public import Silmaril.SSA.IndexedLambdaSSA.Flat.Infinite.Defs

/-! # Divergence through the binders of a compact switch -/

public section

namespace Silmaril.Proofs.SSA.IndexedLambdaSSA.Flat.Infinite

open Silmaril.Isotope Silmaril.SSA.IndexedLambdaSSA Silmaril.SSA.IndexedLambdaSSA.Flat.Infinite
open LambdaSSA.Semantics (Env extend extend_rename)
open LambdaSSA.Semantics.External (Diverges)

universe u v w
variable {Φ : Type u} {α : Type v} {σ : Type w} {p : Profile} {l m n k : Nat}
  {instr : Φ → Value α → σ → Value α → σ → Prop} {prim : Φ → Value α → σ → Prop}
  {env : Env α} {s : σ}

private theorem br_iff (i : Nat) (a : LambdaSSA.Tm Φ) :
    Diverges instr prim (.region env (.br i a) s) ↔
      LambdaSSA.Semantics.Tm.ExternalDiverges instr prim env a s := by
  constructor
  · intro h
    cases h.unfold with
    | core h => cases h
    | br h => exact h
  · exact fun h => .fold (.br h)

private theorem let₁_iff (a : LambdaSSA.Tm Φ) (r : LambdaSSA.Region Φ) :
    Diverges instr prim (.region env (.let₁ a r) s) ↔
      LambdaSSA.Semantics.Tm.ExternalDiverges instr prim env a s ∨
        ∃ x t, LambdaSSA.Semantics.Tm.Eval instr env a s x t ∧
          Diverges instr prim (.region (extend env x) r t) := by
  constructor
  · intro h
    cases h.unfold with
    | let₁_arg h => exact .inl h
    | core h => cases h with | let₁ ha hr => exact .inr ⟨_, _, ha, hr⟩
  · rintro (h | ⟨_, _, ha, hr⟩)
    · exact .fold (.let₁_arg h)
    · exact .fold_core (.let₁ ha hr)

private theorem let₂_iff (a : LambdaSSA.Tm Φ) (r : LambdaSSA.Region Φ) :
    Diverges instr prim (.region env (.let₂ a r) s) ↔
      LambdaSSA.Semantics.Tm.ExternalDiverges instr prim env a s ∨
        ∃ x y t, LambdaSSA.Semantics.Tm.Eval instr env a s (.pair x y) t ∧
          Diverges instr prim (.region (extend (extend env x) y) r t) := by
  constructor
  · intro h
    cases h.unfold with
    | let₂_arg h => exact .inl h
    | core h => cases h with | let₂ ha hr => exact .inr ⟨_, _, _, ha, hr⟩
  · rintro (h | ⟨_, _, _, ha, hr⟩)
    · exact .fold (.let₂_arg h)
    · exact .fold_core (.let₂ ha hr)

private theorem skip (env : Env α) (tmp x : Value α) :
    ∀ i, extend (extend env tmp) x (DeBruijn.lift Nat.succ i) = extend env x i :=
  extend_rename (fun _ => rfl) x

private theorem dispatch_iff (a : LambdaSSA.Tm Φ) (r : Fin (k + 1) → LambdaSSA.Region Φ) :
    Diverges instr prim (.region env (Region.dispatch a r) s) ↔
      LambdaSSA.Semantics.Tm.ExternalDiverges instr prim env a s ∨
        ∃ j x t, LambdaSSA.Semantics.Tm.Eval instr env a s (variant j x) t ∧
          Diverges instr prim (.region (extend env x) (r j) t) := by
  induction k generalizing a env s with
  | zero =>
    rw [Region.dispatch, let₁_iff]
    constructor
    · rintro (h | ⟨x, t, ha, hr⟩)
      · exact .inl h
      · exact .inr ⟨0, x, t, ha, hr⟩
    · rintro (h | ⟨i, x, t, ha, hr⟩)
      · exact .inl h
      · rw [Fin.eq_zero i] at hr
        exact .inr ⟨x, t, ha, hr⟩
  | succ k ih =>
    cases k with
    | zero =>
      constructor
      · intro h
        cases h.unfold with
        | case_arg h => exact .inl h
        | core h =>
          cases h with
          | case_inl ha hr => exact .inr ⟨0, _, _, ha, hr⟩
          | case_inr ha hr => exact .inr ⟨1, _, _, ha, hr⟩
      · rintro (h | ⟨i, x, t, ha, hr⟩)
        · exact .fold (.case_arg h)
        · revert ha hr
          refine Fin.cases (fun ha hr => .fold_core (.case_inl ha hr)) (fun j => ?_) i
          rw [Fin.eq_zero j]
          exact fun ha hr => .fold_core (.case_inr ha hr)
    | succ k =>
      constructor
      · intro h
        cases h.unfold with
        | case_arg h => exact .inl h
        | core h =>
          cases h with
          | case_inl ha hr => exact .inr ⟨0, _, _, ha, hr⟩
          | case_inr ha hr =>
            rcases (ih _ _).mp hr with bad | ⟨j, x, t, lookup, selected⟩
            · cases bad
            · cases lookup
              exact .inr ⟨j.succ, x, _, ha, (Diverges.renameVars_iff (skip env _ x)).mp selected⟩
      · rintro (h | ⟨i, x, t, ha, hr⟩)
        · exact .fold (.case_arg h)
        · revert ha hr
          refine Fin.cases (fun ha hr => .fold_core (.case_inl ha hr)) (fun j ha hr => ?_) i
          exact .fold_core (.case_inr ha ((ih _ _).mpr (.inr ⟨j, x, t, .var,
            (Diverges.renameVars_iff (skip env _ x)).mpr hr⟩)))

theorem local_iff (ι : Fin l → Fin m) (target : Fin m) (r : Flat p Φ l n) :
    Diverges instr prim (.region env (r.expandTo ι target).erase s) ↔
      LocalDivergence instr prim env r s := by
  induction r generalizing env s with
  | @switch _ k f a r ih =>
    cases k with
    | zero =>
      simp only [Flat.expandTo, Flat.dispatch, LambdaSSA.Flat.erase, Morphism.CaseSSA.erase,
        Operand.erase_expand, br_iff, LocalDivergence]
      constructor
      · intro h
        cases h with | abort_arg ha => exact .inl ha
      · rintro (h | ⟨j, _⟩)
        · exact .abort_arg h
        · exact j.elim0
    | succ k =>
      simp only [Flat.expandTo, Flat.erase_dispatch, Operand.erase_expand, dispatch_iff, ih,
        LocalDivergence, OperandDiverges, Operand.Eval, Expr.Eval]
  | _ =>
    simp only [Flat.expandTo, LambdaSSA.Flat.erase, Operand.erase_expand, br_iff, let₁_iff, let₂_iff,
      LocalDivergence, OperandDiverges, Operand.Eval, Expr.Eval, *]

theorem no_local (r : Flat p Φ l n) : ¬ LocalDivergence instr (fun _ _ _ => False) env r s := by
  induction r generalizing env s with
  | br => exact fun h => h.false
  | let₁ _ _ ih => rintro (h | ⟨_, _, _, h⟩) <;> first | exact h.false | exact ih h
  | split _ _ _ ih => rintro (h | ⟨_, _, _, _, h⟩) <;> first | exact h.false | exact ih h
  | switch _ _ _ ih => rintro (h | ⟨i, _, _, _, h⟩) <;> first | exact h.false | exact ih i h

end Silmaril.Proofs.SSA.IndexedLambdaSSA.Flat.Infinite
