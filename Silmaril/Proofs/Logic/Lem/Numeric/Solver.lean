module

public import Silmaril.Logic.Lem.Numeric.Solver.Defs

public section

namespace Silmaril.Logic.Lem.Numeric.Solver.Proofs

open Core (NumExpr)
open Lean.Grind.CommRing (Expr Mon Poly Power)

variable {n k : Nat}

private def table (f : Nat → Nat) : Nat → Lean.RArray Int
  | 0 => .leaf 0
  | m + 1 => .branch m (table f m) (.leaf (f m))

private theorem table_get (f : Nat → Nat) (m i : Nat) (h : i < m) :
    (table f m).getImpl i = ↑(f i) := by
  induction m with
  | zero => omega
  | succ m ih =>
    simp only [table, Lean.RArray.getImpl]
    split
    · apply ih; assumption
    · have : i = m := by omega
      subst i
      rfl

private theorem table_pos (f : Nat → Nat) (m i : Nat) : 0 ≤ (table f m).getImpl i := by
  induction m <;> simp only [table, Lean.RArray.getImpl]
  · exact Int.le_refl _
  · split <;> omega

private def ctx (ν : Assignment k) := table (fun i => if h : i < k then ν ⟨i, h⟩ else 0) k

private theorem eval_reflect (ν : Assignment k) (a : NumExpr k) :
    (reflect a).denote (ctx ν) = ↑(a.eval ν) := by
  induction a with
  | var i =>
    change (ctx ν).get i.val = ↑(ν i)
    rw [Lean.RArray.get_eq_getImpl, ctx, table_get _ _ _ i.isLt, dite_eq_left i.isLt]
  | lit v => rfl
  | add x y hx hy =>
    change (reflect x).denote (ctx ν) + (reflect y).denote (ctx ν) = ↑(x.eval ν + y.eval ν)
    rw [hx, hy, Int.natCast_add]
  | mul x y hx hy =>
    change (reflect x).denote (ctx ν) * (reflect y).denote (ctx ν) = ↑(x.eval ν * y.eval ν)
    rw [hx, hy, Int.natCast_mul]

private theorem mon_nonneg (ν : Assignment k) (m : Mon) : 0 ≤ m.denote (ctx ν) := by
  induction m with
  | unit => change (0 : Int) ≤ 1; decide
  | mult p m ih =>
    apply Int.mul_nonneg _ ih
    rw [Power.denote_eq]
    apply Int.pow_nonneg
    change 0 ≤ (ctx ν).get p.x
    rw [Lean.RArray.get_eq_getImpl]
    exact table_pos _ _ _

private theorem poly_nonneg (ν : Assignment k) (p : Poly) (h : nonneg p) :
    0 ≤ p.denote (ctx ν) := by
  induction p with
  | num z => exact of_decide_eq_true h
  | add z m p ih =>
    obtain ⟨hz, hp⟩ := Bool.and_eq_true_iff.mp h
    exact Int.add_nonneg (Int.mul_nonneg (of_decide_eq_true hz) (mon_nonneg ν m)) (ih hp)

private theorem direct (ν : Assignment k) {a b : NumExpr k} (h : nonneg (gap a b)) :
    a.eval ν ≤ b.eval ν := by
  have e := poly_nonneg ν _ h
  rw [gap, Expr.denote_toPoly] at e
  change 0 ≤ (reflect b).denote (ctx ν) - (reflect a).denote (ctx ν) at e
  rw [eval_reflect, eval_reflect] at e
  omega

private theorem bound (ν : Assignment k) {a b u v : NumExpr k}
    (h : usingBound a b u v) (h' : u.eval ν ≤ v.eval ν) : a.eval ν ≤ b.eval ν := by
  have e := direct ν h
  simp only [NumExpr.eval] at e
  omega

private theorem le_sound {cs : List (Constraint k)} {a b : NumExpr k}
    (h : le cs a b) : Entails cs (.le a b) := by
  intro ν ok
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact direct ν h
  obtain ⟨c, mem, use⟩ := List.any_eq_true.mp h
  have hc := ok c mem
  cases c with
  | le _ _ => exact bound ν use hc
  | eq _ _ =>
    rcases Bool.or_eq_true_iff.mp use with h | h
    · exact bound ν h (Nat.le_of_eq hc)
    · exact bound ν h (Nat.le_of_eq hc.symm)

theorem sound {cs : List (Constraint k)} {c : Constraint k}
    (h : proves cs c) : Entails cs c := by
  cases c with
  | le _ _ => exact le_sound h
  | eq _ _ =>
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
    exact fun ν ok => Nat.le_antisymm (le_sound ha ν ok) (le_sound hb ν ok)

theorem compatible_sound {cs : List (Constraint k)} {a b : Ty n k}
    (h : compatible cs a b) (ν : Assignment k) (ok : Satisfies cs ν) :
    a.erase ν = b.erase ν := by
  induction a generalizing b <;> cases b <;>
    simp only [compatible, Bool.false_eq_true, beq_iff_eq, Bool.and_eq_true] at h
  case named.named c ws as ih d vs bs =>
    split at h
    · subst d
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [Ty.erase, Core.Ty.specialize, Core.Ty.named.injEq, heq_eq_eq, true_and]
      exact ⟨funext fun i => sound (h.1 i) ν ok, funext fun i => ih i (h.2 i)⟩
    · contradiction
  all_goals simp only [Ty.erase] <;> grind

private theorem pivot_inj {l : Nat} (i : Fin l) (e : NumExpr l × NumExpr k)
    (h : (pivot? i e).isSome) (μ μ' : Assignment l) (eq : e.1.eval μ = e.1.eval μ') :
    μ i = μ' i := by
  unfold pivot? at h
  dsimp only at h
  split at h
  · rename_i valid
    have h₁ := sound valid.2 μ (by simp [Satisfies])
    have h₂ := sound valid.2 μ' (by simp [Satisfies])
    simp only [Constraint.holds, NumExpr.eval] at h₁ h₂
    exact Nat.mul_left_cancel valid.1 (Nat.add_left_cancel (h₁.symm.trans (eq.trans h₂)))
  · contradiction

theorem solve?_unique {l : Nat} {cs : List (Constraint k)} {eqs : Equations l k}
    {σ : Fin l → NumExpr k} (h : solve? cs eqs = some σ)
    (ν : Assignment k) (ok : Satisfies cs ν) (μ : Assignment l) :
    Solves eqs μ ν ↔ μ = fun i => (σ i).eval ν := by
  unfold solve? at h
  dsimp only at h
  split at h <;> try contradiction
  rename_i found
  split at h <;> try contradiction
  rename_i valid
  have witness : Solves eqs (fun i => (σ i).eval ν) ν := by
    intro e mem
    have hv := sound (List.all_eq_true.mp valid e mem) ν ok
    simpa only [Constraint.holds, NumExpr.eval_subst, Option.some.inj h] using hv
  refine ⟨fun other => funext fun i => ?_, fun e => e.symm ▸ witness⟩
  have hi : (eqs.findSome? (pivot? i)).isSome := by
    simpa only [Vector.getElem_ofFn] using found i
  obtain ⟨e, mem, hp⟩ := List.findSome?_isSome_iff.mp hi
  exact pivot_inj i e hp _ _ ((other e mem).trans (witness e mem).symm)

end Silmaril.Logic.Lem.Numeric.Solver.Proofs
