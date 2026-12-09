module

public import Silmaril.Logic.Smt.DPLLT.Arith.Defs
public import Silmaril.Logic.Smt.DPLLT.Thms
public import Silmaril.Logic.LinArith.Thms
public import Silmaril.Logic.LinArith.Integer.Thms

public section

namespace Silmaril.Logic.Smt.DPLLT.Arith.Proofs

open Silmaril.Logic.LinArith (Ineq System)

variable {U : Type} {A : Uflia.Signature U}

/-- The value of a linear form at an integer point. -/
def Linear.eval (a : Linear) (x : LinArith.Integer.Assignment) : Int :=
  (a.coeffs.map fun e => e.2 * x e.1).sum + a.constant

open Classical in
/-- Each named variable takes the value of the leaf with that name. -/
noncomputable def valuation (k : LeafKey A) (M : Uflia.Model A) : LinArith.Integer.Assignment := fun j =>
  if h : ∃ t, k.key t = some j then M.eval (Classical.choose h) else 0

theorem valuation_key {k : LeafKey A} {M : Uflia.Model A} {t : Uflia.Term A .int} {j : Nat}
    (h : k.key t = some j) : valuation k M j = M.eval t := by
  have e : ∃ t, k.key t = some j := ⟨t, h⟩
  simp only [valuation, e, dite_true]
  rw [k.injective (Classical.choose_spec e) h]

/-- Integer evaluation, with the carrier unfolded for `omega`. -/
noncomputable def value (M : Uflia.Model A) (t : Uflia.Term A .int) : Int := M.eval t

theorem eval_add (a b : Linear) (x : LinArith.Integer.Assignment) :
    Linear.eval (a.add b) x = Linear.eval a x + Linear.eval b x := by
  simp only [Linear.eval, Linear.add, List.map_append, List.sum_append]; ring

theorem eval_scale (c : Int) (a : Linear) (x : LinArith.Integer.Assignment) :
    Linear.eval (a.scale c) x = c * Linear.eval a x := by
  simp only [Linear.eval, Linear.scale, List.map_map, Function.comp_def, mul_add]
  congr 1
  rw [← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro e _
  ring

theorem eval_sub (a b : Linear) (x : LinArith.Integer.Assignment) :
    Linear.eval (a.sub b) x = Linear.eval a x - Linear.eval b x := by
  rw [Linear.sub, eval_add, eval_scale]; ring

theorem holds_atMost (a : Linear) (bound : Int) (x : LinArith.Integer.Assignment) :
    LinArith.Integer.Holds (a.atMost bound) x ↔ Linear.eval a x ≤ bound := by
  simp only [LinArith.Integer.Holds, LinArith.Integer.eval, Linear.atMost, Linear.eval]
  omega

theorem leaf_eval {k : LeafKey A} {M : Uflia.Model A} {t : Uflia.Term A .int} {a : Linear}
    (h : leaf k t = some a) : M.eval t = Linear.eval a (valuation k M) := by
  simp only [leaf, Option.map_eq_some_iff] at h
  obtain ⟨j, hj, rfl⟩ := h
  simp [Linear.eval, valuation_key hj]

theorem linear_eval (k : LeafKey A) (M : Uflia.Model A) {sort : Uflia.SortCode U}
    (t : Uflia.Term A sort) (hs : sort = .int) {a : Linear} (h : linear k t hs = some a) :
    cast (congrArg M.carriers.value hs) (M.eval t) = Linear.eval a (valuation k M) := by
  induction t generalizing a with
  | var i => exact i.elim0
  | app op args ih =>
    change Uflia.Operation A _ _ _ at op
    cases op with
    | integer c =>
      simp only [linear, Option.some.injEq] at h
      subst h; simp [Linear.eval]; rfl
    | add =>
      simp only [linear, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨b, hb, c, hc, rfl⟩ := h
      rw [eval_add, ← ih 0 rfl hb, ← ih 1 rfl hc]; rfl
    | sub =>
      simp only [linear, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨b, hb, c, hc, rfl⟩ := h
      rw [eval_sub, ← ih 0 rfl hb, ← ih 1 rfl hc]; rfl
    | scale c =>
      simp only [linear, Option.map_eq_some_iff] at h
      obtain ⟨b, hb, rfl⟩ := h
      rw [eval_scale, ← ih 0 rfl hb]; rfl
    | uf symbol =>
      subst hs
      exact leaf_eval h
    | ite s =>
      subst hs
      exact leaf_eval h
    | boolean | le | lt | eq | not | and | or => cases hs

theorem linear_eval_int {k : LeafKey A} {M : Uflia.Model A} {t : Uflia.Term A .int} {a : Linear}
    (h : linear k t rfl = some a) : M.eval t = Linear.eval a (valuation k M) :=
  linear_eval k M t rfl h

theorem difference_holds {k : LeafKey A} {M : Uflia.Model A} {s t : Uflia.Term A .int}
    {bound : Int} {r : Ineq} (h : difference k s t bound = some r)
    (hst : value M s - value M t ≤ bound) :
    LinArith.Integer.Holds r (valuation k M) := by
  simp only [difference, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨a, ha, b, hb, rfl⟩ := h
  rw [holds_atMost, eval_sub, ← linear_eval_int ha, ← linear_eval_int hb]
  exact hst

/-- Every row of a supported literal holds at the valuation of a model of the literal. -/
theorem literalRows_holds (k : LeafKey A) (M : Uflia.Model A) {sort : Uflia.SortCode U}
    (φ : Uflia.Term A sort) (positive : Bool) (hs : sort = .bool) {rows : System}
    (h : literalRows k φ positive hs = some rows)
    (hφ : cast (congrArg M.carriers.value hs) (M.eval φ) = positive) :
    ∀ r ∈ rows, LinArith.Integer.Holds r (valuation k M) := by
  cases φ with
  | var i => exact i.elim0
  | app op args =>
    change Uflia.Operation A _ _ _ at op
    cases op with
    | le =>
      cases positive with
      | true =>
        simp only [literalRows, Option.map_eq_some_iff] at h
        obtain ⟨r, hr, rfl⟩ := h
        have : value M (args 0) ≤ value M (args 1) := of_decide_eq_true hφ
        simpa using difference_holds hr (by omega)
      | false =>
        simp only [literalRows, Option.map_eq_some_iff] at h
        obtain ⟨r, hr, rfl⟩ := h
        have : ¬ value M (args 0) ≤ value M (args 1) := of_decide_eq_false hφ
        simpa using difference_holds hr (by omega)
    | lt =>
      cases positive with
      | true =>
        simp only [literalRows, Option.map_eq_some_iff] at h
        obtain ⟨r, hr, rfl⟩ := h
        have : value M (args 0) < value M (args 1) := of_decide_eq_true hφ
        simpa using difference_holds hr (by omega)
      | false =>
        simp only [literalRows, Option.map_eq_some_iff] at h
        obtain ⟨r, hr, rfl⟩ := h
        have : ¬ value M (args 0) < value M (args 1) := of_decide_eq_false hφ
        simpa using difference_holds hr (by omega)
    | eq s =>
      cases s with
      | int =>
        cases positive with
        | true =>
          simp only [literalRows, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
            Option.some.injEq] at h
          obtain ⟨r, hr, r', hr', rfl⟩ := h
          have : value M (args 0) = value M (args 1) :=
            @of_decide_eq_true _ (Classical.propDecidable _) hφ
          intro q hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl
          · exact difference_holds hr (by omega)
          · exact difference_holds hr' (by omega)
        | false => simp [literalRows] at h
      | bool | user => cases positive <;> simp [literalRows] at h
    | uf | boolean | ite | not | and | or => cases positive <;> simp [literalRows] at h
    | integer | add | sub | scale => cases hs

theorem trailRows_holds (k : LeafKey A) {atoms : AtomMap A} {M : Uflia.Model A}
    (σ : Trail atoms) {rows : System} (h : trailRows k atoms σ = some rows)
    (hσ : σ.Holds M) : LinArith.Integer.Satisfies rows (valuation k M) := by
  induction σ generalizing rows with
  | nil =>
    simp only [trailRows, Option.some.injEq] at h
    subst h; intro r hr; simp at hr
  | cons l σ ih =>
    simp only [trailRows, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨r, hr, rs, hrs, rfl⟩ := h
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · apply literalRows_holds k M _ l.positive rfl hr _ q hq
      have hl := hσ l List.mem_cons_self
      obtain ⟨i, p⟩ := l
      cases p with
      | true => exact hl
      | false =>
        change (!(M.eval atoms.formulas[i])) = true at hl
        simpa using hl
    · exact ih hrs (fun l' hl' => hσ l' (List.mem_cons_of_mem _ hl')) q hq

theorem check_sound {rows : System} {c : Certificate} (h : c.check rows = true) :
    ¬ LinArith.Integer.Feasible rows := by
  cases c with
  | farkas weights =>
    exact fun hf => LinArith.checkCert_sound (K := ℚ) h (LinArith.Integer.feasible_relaxation hf)
  | split certificate => exact LinArith.Integer.checkSplit_sound h

theorem blockingClause_negation {atoms : AtomMap A} (C : Clause atoms) :
    (negation C).blockingClause = C := by
  simp [negation, Trail.blockingClause, Function.comp_def]

theorem checkClause_sound {k : LeafKey A} {atoms : AtomMap A} {C : Clause atoms}
    {c : Certificate} (h : checkClause k atoms C c = true) : ValidClause atoms C := by
  unfold checkClause at h
  split at h
  · rename_i rows hrows
    rw [← blockingClause_negation C, valid_blockingClause_iff]
    exact fun M hM => check_sound h ⟨_, trailRows_holds k _ hrows hM⟩
  · exact absurd h Bool.false_ne_true

end Silmaril.Logic.Smt.DPLLT.Arith.Proofs
