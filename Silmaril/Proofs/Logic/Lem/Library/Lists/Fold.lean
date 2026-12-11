module

public import Silmaril.Logic.Lem.Library.Lists.Fold.Defs

public section
namespace Silmaril.Logic.Lem.Library.Lists.Proofs
open Core Recursion.Spine
variable {F : Fragment} {I : TypeModel} {n : Nat} {d : Fold} {a b : Ty n}
    {e : Arms F a (d.ty a b)} {q : Compiled e} (h : d.Matches q) (M : Model F)

private theorem same_pos {t : Ty n} (p r : Focus a t) (h : p.index = r.index) : p = r := by
  induction p <;> cases r <;> simp_all [Focus.index]
  grind

theorem valid (h : d.Matches q) (M : Model F) : e.Valid (M.sum (d.model a b)) := by
  have pos : e.pos = d.pos a b := same_pos _ _ h.focus
  let N := M.sum (d.model a b)
  intro δ xs
  rw [pos]
  cases xs with
  | nil =>
    rw [Arms.value, ← q.nil, Term.value, Term.eval_map, h.base]
    cases d <;> intro f z <;> rfl
  | cons x xs =>
    let η := (((Recursion.emptyEnv δ).push (a := a) x).push (a := .list a) xs).push
      (a := d.ty a b) (Fold.expected a b δ d)
    have same : e.pos.At xs (N _ (.inr .fresh) δ) (Fold.expected a b δ d) := by
      rw [pos]
      exact fun _ _ => rfl
    have eq : e.value N δ (x :: xs) = q.step.eval M δ η := q.cons.eval N η same
    rw [eq, h.cons]
    cases d <;> intro f z <;> rfl

end Silmaril.Logic.Lem.Library.Lists.Proofs
