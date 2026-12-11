module

public import Silmaril.Logic.Lem.Recursion.Signed.Terms

public section
namespace Silmaril.Logic.Lem.Recursion.Signed.Proofs
open Core Indreln.Binders
open Elaboration (IntOp)

private theorem operations {α : Type} (h : α = Int)
    (eq gt : α → α → Bool) (sub add : α → α → α) (z y s a : α)
    (ok : (∀ x y, eq x y = true ↔ x = y) ∧ HEq gt IntOp.gt.run ∧ HEq sub IntOp.sub.run ∧
      HEq add IntOp.add.run ∧ cast h z = 0 ∧ cast h y = 0 ∧ cast h s = 1 ∧ cast h a = 1) (n : Int) :
    let x := cast h.symm n
    (eq x z = true ↔ n = 0) ∧ (gt x y = true ↔ n > 0) ∧
      sub x s = cast h.symm (n - 1) ∧ add x a = cast h.symm (n + 1) := by
  cases h
  obtain ⟨he, hg, hs, ha, rfl, rfl, rfl, rfl⟩ := ok
  rw [eq_of_heq hg, eq_of_heq hs, eq_of_heq ha]
  exact ⟨he n 0, decide_eq_true_iff, rfl, rfl⟩

variable {F : Fragment} {a i t : Ty 0} {D : TypeModel} (M : Model F)

private theorem eval_closed (u : Closed F t) (ρ : Env Fin.elim0 (inputs a i)) :
    (rename (embed a i) u).eval M Fin.elim0 ρ = u.value M Fin.elim0 := by
  rw [eval_rename, Term.value]
  exact congrArg _ (funext fun j => j.elim0)

theorem validates (h : @V D i = Int) (q : Template F a i) (g : Hom Data.fragment F)
    (std : M.reduct g = Data.model) (u : Body F a i)
    (eq : Directives.Linker.beta u = q.term g) (ok : q.Correct M h) :
    q.toProgram.Validates M h u := by
  intro f
  funext b n
  obtain ⟨hz, hp, hs, ha⟩ := operations h _ _ _ _ _ _ _ _ ok n
  unfold atInt unfoldBody
  rw [← Directives.Linker.eval_beta M Fin.elim0 _ u, eq]
  simp only [Template.term, branch, Operand.term, Term.eval, Term.eval_map, std, eval_closed]
  let x := cast h.symm n
  change (if (show Bool from q.zero.op.value M Fin.elim0 x (q.zero.arg.value M Fin.elim0)) = true then _ else
    if (show Bool from q.pos.op.value M Fin.elim0 x (q.pos.arg.value M Fin.elim0)) = true then
      q.mul.value M Fin.elim0 (f b (q.prev.op.value M Fin.elim0 x (q.prev.arg.value M Fin.elim0))) b
    else q.div.value M Fin.elim0 (f b (q.next.op.value M Fin.elim0 x (q.next.arg.value M Fin.elim0))) b) = _
  simp only [x, hz, hp, hs, ha, step]

end Silmaril.Logic.Lem.Recursion.Signed.Proofs
