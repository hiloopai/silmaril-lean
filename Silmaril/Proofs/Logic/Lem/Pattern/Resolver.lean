module

public import Silmaril.Logic.Lem.Pattern.Resolver.Defs

public section

namespace Silmaril.Logic.Lem.Pattern.Proofs

open Core

private theorem mapM_ok {α β : Type} (f : α → Result β) (xs : List α) {ys : List β}
    (h : xs.mapM f = .ok ys) : xs.map f = ys.map Except.ok := by
  induction xs generalizing ys with
  | nil => cases h; rfl
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    cases hx : f x <;> cases hs : xs.mapM f <;> rw [hx, hs] at h <;> cases h
    simp only [List.map_cons, hx, ih hs]

variable [TypeModel] [Observations] {F : Fragment} {M : Model F} {n : Nat} {R : Resolver M n}
  {l : Locals n} {a r : Ty n} {body : Resolver.Body F r}
  {rows : List (Surface.Pattern × Surface.Expr)} {cs : List (Clause M l a r)}

theorem arms_spec (h : R.arms l a r body rows = .ok cs) :
    rows.length = cs.length ∧ ∀ (i : Nat) c, cs[i]? = some c →
      ∃ src rhs, rows[i]? = some (src, rhs) ∧ R.resolve l src a = .ok ⟨c.pat, c.linear⟩ ∧
        body (c.pat.scope l) rhs = .ok c.body := by
  have eq := mapM_ok (R.arm l a r body) rows h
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
    change (body (p.val.scope l) rhs >>= fun t => pure ⟨p.val, p.property, t⟩) = .ok c at he
    cases hb : body (p.val.scope l) rhs <;> rw [hb] at he <;> cases he
    exact ⟨src, rhs, hr, hp, hb⟩

end Silmaril.Logic.Lem.Pattern.Proofs
