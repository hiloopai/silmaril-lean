module

public import Silmaril.Logic.Lem.Library.Boolean.Defs

public section
namespace Silmaril.Logic.Lem.Library.Boolean.Proofs
open Core Elaboration

variable {t : Surface.Target} {ns out : Namespace} {os : List Op} {ds : List Surface.Decl}

theorem exports (h : Bound t ns os ds out) :
    out = os.foldl (fun e o => o.publish e) ns := by
  induction h with
  | done => rfl
  | bind _ _ ih => exact ih
  | pass _ _ ih => exact ih

theorem source (h : Bound t ns os ds out) {o : Op} (ho : o ∈ os) :
    ∃ prev next a b before after, os = prev ++ o :: next ∧ ds = before ++ a :: b :: after ∧
      Binds t (prev.foldl (fun e v => v.publish e) ns) o a.val b.val := by
  induction h with
  | done => cases ho
  | @bind ns v vs a b ds out e _ ih =>
    rcases List.mem_cons.mp ho with rfl | rest
    · exact ⟨[], vs, a, b, [], ds, rfl, rfl, e⟩
    · obtain ⟨pre, post, x, y, first, last, rfl, rfl, hb⟩ := ih rest
      exact ⟨v :: pre, post, x, y, a :: b :: first, last, rfl, rfl, hb⟩
  | @pass ns os d ds out _ _ ih =>
    obtain ⟨pre, post, x, y, first, last, rfl, rfl, hb⟩ := ih ho
    exact ⟨pre, post, x, y, d :: first, last, rfl, rfl, hb⟩

attribute [local instance] TypeModel.unit

theorem realizes {o : Op} {rhs} (h : Equation ns o rhs) :
    (∃ rows cs, o.rows? rhs = some rows ∧ resolver.arms [] o.input .bool literalBody rows = .ok cs ∧
      ∀ x y v, (∃ i, Pattern.First (l := []) Fin.elim0 (fun j => j.elim0)
        ((o.argument x y).value patternModel Fin.elim0) cs i v) ↔ v = o.result x y) ∨
    (∃ body : Body world.frag ⟨0, o.ty⟩, Lowers world ns [] [] Fin.elim0 rhs.val o.ty body.erase ∧
      ∀ x y, applyBody o body x y = o.result x y) := by
  cases h with
  | term body eq => exact Or.inr ⟨body.term, body.lowers, eq⟩
  | table rows cs shape resolved eq =>
    left
    refine ⟨rows, cs, shape, resolved, fun x y v => ?_⟩
    have hit := (Pattern.compile_iff (l := []) resolver.data Fin.elim0 (fun j => j.elim0)
      (o.argument x y) (.bool false)).mp (eq x y)
    obtain ⟨i, hi⟩ := hit
    exact ⟨fun ⟨_, hv⟩ => (Pattern.First.unique _ hv hi).2, fun e => e ▸ ⟨i, hi⟩⟩

end Silmaril.Logic.Lem.Library.Boolean.Proofs
