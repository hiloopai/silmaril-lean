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

private theorem gap_eval (ν : Assignment k) (a b : NumExpr k) :
    (gap a b).denote (ctx ν) = (b.eval ν : Int) - a.eval ν := by
  rw [gap, Expr.denote_toPoly]
  change (reflect b).denote (ctx ν) - (reflect a).denote (ctx ν) = _
  rw [eval_reflect, eval_reflect]

private theorem direct (ν : Assignment k) {a b : NumExpr k} (h : nonneg (gap a b)) :
    a.eval ν ≤ b.eval ν := by
  have e := poly_nonneg ν _ h
  rw [gap_eval] at e
  omega

private theorem row_nonneg (ν : Assignment k) {cs : List (Constraint k)} (ok : Satisfies cs ν)
    {mode r} (h : r ∈ cs.flatMap (rows mode)) : 0 ≤ r.denote (ctx ν) := by
  obtain ⟨c, hc, hr⟩ := List.mem_flatMap.mp h
  have bound := ok c hc
  cases c with
  | le a b =>
    cases mode <;> simp [rows] at hr
    subst r
    rw [gap_eval]
    change a.eval ν ≤ b.eval ν at bound
    omega
  | eq a b =>
    change a.eval ν = b.eval ν at bound
    simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> rw [gap_eval, bound] <;> omega

/-- Factor selection needs no correctness assumption. Every proposed
multiplier is a monomial on natural numbers and the entire premise is
multiplied, including its constant coefficient. -/
private theorem candidate_nonneg (ν : Assignment k) {cs : List (Constraint k)} (ok : Satisfies cs ν)
    {mode target degree r} (h : r ∈ Residual.candidates (cs.flatMap (rows mode)) target degree) :
    0 ≤ r.denote (ctx ν) := by
  unfold Residual.candidates at h
  split at h
  · exact row_nonneg ν ok h
  rcases List.mem_append.mp h with h | h
  · exact row_nonneg ν ok h
  obtain ⟨s, hs, h⟩ := List.mem_flatMap.mp h
  obtain ⟨m, _, rfl⟩ := List.mem_map.mp h
  rw [Poly.denote_mulMon]
  exact Int.mul_nonneg (Int.mul_nonneg (by decide) (mon_nonneg ν m)) (row_nonneg ν ok hs)

/-- Isolate the queue discipline from the arithmetic invariant. -/
private theorem reached {rs : List Poly} {degree : Nat} {P : Residual → Prop}
    (step : ∀ p term r q, P p → r ∈ Residual.candidates rs term.1 degree → p.cancel? term r = some q → P q)
    {fuel seen todo v} (all : ∀ p ∈ todo, P p)
    (h : Residual.search rs fuel seen todo degree = some v) : nonneg v.poly ∧ P v := by
  induction fuel generalizing seen todo with
  | zero => cases todo <;> contradiction
  | succ fuel ih =>
    cases todo with
    | nil => contradiction
    | cons p ps =>
      obtain ⟨hp, rest⟩ := List.forall_mem_cons.mp all
      simp only [Residual.search] at h
      split at h
      · cases Option.some.inj h
        exact ⟨by assumption, hp⟩
      split at h
      · exact ih rest h
      apply ih _ h
      intro q mem
      rcases List.mem_append.mp (List.mem_of_mem_take mem) with old | child
      · exact rest _ old
      split at child
      · contradiction
      obtain ⟨r, hr, hq⟩ := List.mem_filterMap.mp child
      exact step _ _ _ _ hp hr hq

/-- The scale stays positive and the remainder is bounded above by
that multiple of the original gap on every admitted assignment. -/
private def Bounded (cs : List (Constraint k)) (a b : NumExpr k) (p : Residual) : Prop :=
  0 < p.scale ∧ ∀ ν, Satisfies cs ν →
    p.poly.denote (ctx ν) ≤ (p.scale : Int) * ((b.eval ν : Int) - a.eval ν)

private theorem cancel_bound {cs : List (Constraint k)} {a b : NumExpr k} {mode : Bool} {degree : Nat}
    (p : Residual) (term : Mon × Nat) (r : Poly) (q : Residual) (hp : Bounded cs a b p)
    (hr : r ∈ Residual.candidates (cs.flatMap (rows mode)) term.1 degree)
    (h : p.cancel? term r = some q) : Bounded cs a b q := by
  unfold Residual.cancel? at h
  dsimp only at h
  generalize (-Residual.coefficient term.1 r).toNat = c at h
  generalize c / c.gcd term.2 = s at h
  generalize term.2 / c.gcd term.2 = t at h
  split at h <;> try contradiction
  rename_i pos
  cases Option.some.inj h
  refine ⟨Nat.mul_pos pos hp.1, fun ν ok => ?_⟩
  have lower := Int.mul_nonneg (Int.natCast_nonneg t) (candidate_nonneg ν ok hr)
  have upper := Int.mul_le_mul_of_nonneg_left (hp.2 ν ok) (Int.natCast_nonneg s)
  simp only [Poly.denote_combine, Poly.denote_mulConst, Int.natCast_mul]
  change (s : Int) * p.poly.denote (ctx ν) + -(t : Int) * r.denote (ctx ν) ≤ _
  rw [Int.neg_mul, Int.mul_assoc]
  omega

theorem remainder?_sound {cs : List (Constraint k)} {a b : NumExpr k} {mode fuel p}
    (h : remainder? cs a b mode fuel = some p) :
    0 < p.scale ∧ nonneg p.poly ∧ Entails cs (.le a b) := by
  have initial : Bounded cs a b ⟨gap a b, 1⟩ := by
    exact ⟨Nat.zero_lt_succ _, fun ν _ => by simp [gap_eval]⟩
  have ran : ∃ degree, Residual.search (cs.flatMap (rows mode)) fuel [] [⟨gap a b, 1⟩] degree = some p := by
    simp only [remainder?] at h
    cases e : Residual.search (cs.flatMap (rows mode)) fuel [] [⟨gap a b, 1⟩] <;> simp [e] at h
    · exact ⟨_, h.2⟩
    · exact ⟨0, h ▸ e⟩
  obtain ⟨_, run⟩ := ran
  obtain ⟨hn, pos, upper⟩ := reached (cancel_bound (a := a) (b := b))
    (List.forall_mem_singleton.mpr initial) run
  refine ⟨pos, hn, fun ν ok => ?_⟩
  have h := Int.le_trans (poly_nonneg ν _ hn) (upper ν ok)
  have := Int.nonneg_of_mul_nonneg_right h (by omega)
  change a.eval ν ≤ b.eval ν
  omega

private theorem bound (ν : Assignment k) {a b u v : NumExpr k}
    (h : usingBound a b u v) (h' : u.eval ν ≤ v.eval ν) : a.eval ν ≤ b.eval ν := by
  have e := direct ν h
  simp only [NumExpr.eval] at e
  omega

private theorem le_sound {cs : List (Constraint k)} {a b : NumExpr k}
    (h : le cs a b) : Entails cs (.le a b) := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  case inr =>
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (Bool.and_eq_true_iff.mp h).2
    exact (remainder?_sound hp).2.2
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

theorem width?_sound {cs : List (Constraint k)} {a b w : NumExpr k} {hint : Option (NumExpr k)}
    (h : width? cs a b hint = some w) : Entails cs (.eq (.add a w) b) := by
  apply sound
  cases hint with
  | some e => simp [width?] at h; rw [← h.2]; exact h.1
  | none =>
    simp only [width?] at h
    split at h
    · cases Option.some.inj h; assumption
    cases q : remainder? cs a b true <;> simp [q] at h
    rw [← h.2]
    exact h.1

theorem factor?_sound {cs : List (Constraint k)} {s w q : NumExpr k}
    (h : factor? cs s w = some q) :
    Entails cs (.le (.lit 1) s) ∧ Entails cs (.eq (.mul s q) w) := by
  unfold factor? at h
  split at h <;> try contradiction
  rename_i pos
  obtain ⟨t, _, checked⟩ := List.exists_of_findSome?_eq_some h
  exact ⟨sound pos, sound (Option.filter_eq_some_iff.mp checked).2⟩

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
  split at h
  · rename_i direct
    simpa only [direct, NumExpr.eval] using eq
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
