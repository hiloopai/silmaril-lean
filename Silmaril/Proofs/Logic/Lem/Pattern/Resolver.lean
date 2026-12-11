module

public import Silmaril.Logic.Lem.Pattern.Resolver.Defs
import all Silmaril.Logic.Lem.Pattern.Resolver.Defs

public section

namespace Silmaril.Logic.Lem.Pattern.Proofs

open Core

theorem mapM_ok {α β : Type} (f : α → Result β) (xs : List α) {ys : List β}
    (h : xs.mapM f = .ok ys) : xs.map f = ys.map Except.ok := by
  induction xs generalizing ys with
  | nil => cases h; rfl
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    cases hx : f x <;> cases hs : xs.mapM f <;> rw [hx, hs] at h <;> cases h
    simp only [List.map_cons, hx, ih hs]

section
open Resolver

private theorem checksTuples {ps : List Surface.Pattern} {ts : List Surface.Ty} :
    ((ps.map agreesOnTuples).zipWith (· ·) ts).all id = true ↔
      ∀ pair ∈ ps.zip ts, agreesOnTuples pair.1 pair.2 = true := by
  induction ps generalizing ts with
  | nil => simp
  | cons p ps ih =>
    cases ts with
    | nil => simp
    | cons t ts =>
      simpa [List.all_cons] using and_congr_right (fun _ : agreesOnTuples p t = true => ih (ts := ts))

theorem agreesOnTuples_tuple_iff {s t : Surface.Span} {ps ts} :
    agreesOnTuples ⟨s, .tuple ps⟩ ⟨t, .tuple ts⟩ = true ↔
      ps.length = ts.length ∧ ∀ pair ∈ ps.zip ts, agreesOnTuples pair.1 pair.2 = true := by
  rw [agreesOnTuples]
  simp only [unparenType, Bool.and_eq_true_iff, beq_iff_eq, checksTuples]

end

variable [TypeModel] [Observations] {F : Fragment} {M : Model F} {n : Nat} {R : Resolver M n}
  {l : Locals n} {a r : Ty n} {body : Surface.Pattern → Resolver.Body F r}
  {rows : List (Surface.Pattern × Surface.Expr)} {cs : List (Clause M l a r)}

theorem armsWith_spec (h : R.armsWith l a r body rows = .ok cs) :
    rows.length = cs.length ∧ ∀ (i : Nat) c, cs[i]? = some c →
      ∃ src rhs, rows[i]? = some (src, rhs) ∧ R.resolve l src a = .ok ⟨c.pat, c.linear⟩ ∧
        body src (c.pat.scope l) rhs = .ok c.body := by
  have eq := mapM_ok (fun (row : Surface.Pattern × Surface.Expr) => R.arm l a r (body row.1) row) rows h
  refine ⟨by simpa using congrArg List.length eq, ?_⟩
  intro i c hc
  have e := congrArg (fun xs => xs[i]?) eq
  simp only [List.getElem?_map, hc, Option.map_some] at e
  obtain ⟨⟨src, rhs⟩, hr, he⟩ := Option.map_eq_some_iff.mp e
  unfold Resolver.arm at he
  cases hp : R.resolve l src a with
  | error _ => rw [hp] at he; cases he
  | ok p =>
    rw [hp] at he
    change (body src (p.val.scope l) rhs >>= fun t => pure ⟨p.val, p.property, t⟩) = .ok c at he
    cases hb : body src (p.val.scope l) rhs <;> rw [hb] at he <;> cases he
    exact ⟨src, rhs, hr, hp, hb⟩

variable (R l) (s : Surface.Span)

private theorem check_tuple (ps : List Surface.Pattern) (a : Ty n) :
    R.check l ⟨s, .tuple ps⟩ a = R.tuple s (ps.map (R.check l)) a := by
  rw [Resolver.check]

private theorem check_right (ps : List Surface.Pattern) (last : Surface.Pattern) (a : Ty n) :
    R.tuple s ((ps ++ [last]).map (R.check l)) a =
      R.check l (ps.foldr (fun p q => ⟨s, .tuple [p, q]⟩) last) a := by
  induction ps generalizing a with
  | nil => simp only [List.nil_append, List.map_cons, List.map_nil, Resolver.tuple, List.foldr_nil]
  | cons p ps ih =>
    rw [List.cons_append, List.map_cons, List.foldr_cons, check_tuple]
    generalize he : (ps ++ [last]).map (R.check l) = checks at *
    cases checks with
    | nil => simp at he
    | cons f fs =>
      cases a <;> simp only [List.map_cons, List.map_nil, Resolver.tuple, ih]

theorem resolve_tuple (p last : Surface.Pattern) (ps : List Surface.Pattern) (a : Ty n) :
    R.resolve l ⟨s, .tuple ((p :: ps) ++ [last])⟩ a =
      R.resolve l ((p :: ps).foldr (fun x y => ⟨s, .tuple [x, y]⟩) last) a := by
  unfold Resolver.resolve
  rw [check_tuple, check_right]
  rfl

variable {b : Ty n}

private theorem resolve_iff (p : Surface.Pattern) (v : {t : Pat M a // t.Linear}) :
    R.resolve l p a = .ok v ↔ R.check l p a = .ok v.val := by
  unfold Resolver.resolve
  cases R.check l p a with
  | error err => simp [bind, Except.bind]
  | ok t =>
    by_cases h : t.Linear
    · simp [bind, Except.bind, h, pure, Except.pure, Subtype.ext_iff]
    · simp [bind, Except.bind, h, Resolver.fail, show t ≠ v.val from fun e => h (e.symm ▸ v.property)]

theorem resolve_typed_iff (p : Surface.Pattern) (ty : Surface.Ty) (v : {t : Pat M a // t.Linear}) :
    R.resolve l ⟨s, .typed p ty⟩ a = .ok v ↔
      Resolver.agreesOnTuples p ty = true ∧ R.annotation? ty = some a ∧ R.resolve l p a = .ok v := by
  rw [resolve_iff, Resolver.check]
  cases Resolver.agreesOnTuples p ty <;> by_cases h : R.annotation? ty = some a <;>
    simp [h, resolve_iff, Resolver.fail]

theorem resolve_pair_iff (p q : Surface.Pattern) (v : {t : Pat M (.prod a b) // t.Linear}) :
    R.resolve l ⟨s, .tuple [p, q]⟩ (.prod a b) = .ok v ↔
      ∃ x y, R.resolve l p a = .ok x ∧ R.resolve l q b = .ok y ∧
        v.val = Pat.pair R.data x.val y.val := by
  simp only [resolve_iff, check_tuple, List.map_cons, List.map_nil, Resolver.tuple]
  constructor
  · intro e
    cases hp : R.check l p a <;> cases hq : R.check l q b <;>
      simp [hp, hq, bind, Except.bind, pure, Except.pure] at e
    rename_i x y
    have h := v.property
    rw [← e, Pat.linear_pair_iff] at h
    exact ⟨⟨x, h.1⟩, ⟨y, h.2.1⟩, rfl, rfl, e.symm⟩
  · rintro ⟨x, y, hx, hy, hv⟩
    rw [hx, hy, hv]
    rfl

end Silmaril.Logic.Lem.Pattern.Proofs
