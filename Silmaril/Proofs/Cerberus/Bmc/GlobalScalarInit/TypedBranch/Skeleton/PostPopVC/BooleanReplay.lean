module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Boolean.Defs

public section

namespace Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.BooleanReplay

open Silmaril.Logic.Smt (SE)
open Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr
open Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Boolean
open Replay (meaning)
open Formula (atoms eval)

private theorem agree (f : Formula) {v w : SE → Bool}
    (h : ∀ a ∈ f.atoms, v a = w a) : f.eval v = f.eval w := by
  induction f with
  | atom n => exact h n (by simp [atoms])
  | truth | falsity => rfl
  | neg x ih => rw [eval, eval, ih (by simpa [atoms] using h)]
  | conj x y ix iy | disj x y ix iy | iff x y ix iy =>
    have hx := ix (fun a ha => h a (by simp [atoms,ha]))
    have hy := iy (fun a ha => h a (by simp [atoms,ha]))
    simp [eval,hx,hy]

private theorem table_sound {test : (SE → Bool) → Bool} {xs : List SE} {v w : SE → Bool}
    (ok : table test xs v = true) (same : ∀ n ∉ xs, v n = w n) : test w = true := by
  induction xs generalizing v with
  | nil =>
    have e : v = w := funext (fun n => same n (by simp))
    simpa [table,e] using ok
  | cons a as ih =>
    have both : table test as (assign v a false) = true ∧ table test as (assign v a true) = true := by
      simpa [table] using ok
    have align : ∀ n ∉ as, assign v a (w a) n = w n := by
      intro n hn
      by_cases e : n = a
      · subst n; simp [assign]
      · simpa [assign,e] using same n (by simp [e,hn])
    cases hv : w a with
    | false => exact ih both.1 (by simpa [hv] using align)
    | true => exact ih both.2 (by simpa [hv] using align)

private theorem conjunction_true {ps : List Formula} {v : SE → Bool}
    (h : ∀ p ∈ ps, p.eval v = true) : (ps.foldr Formula.conj Formula.truth).eval v = true := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp [Formula.eval,h p (by simp),ih (fun p hp => h p (List.mem_cons_of_mem _ hp))]

theorem check_sound {ps : List Formula} {q : Formula} {v : SE → Bool}
    (checked : Replay.Boolean.check ps q = true) (hs : ∀ p ∈ ps, p.eval v = true) : q.eval v = true := by
  let f := entailment ps q
  let w := fun a => if a ∈ f.atoms then v a else false
  have ok : table f.eval f.atoms.eraseDups (fun _ => false) = true := by
    have h : f.atoms.eraseDups.length ≤ 12 ∧ table f.eval f.atoms.eraseDups (fun _ => false) = true := by
      simpa [Replay.Boolean.check, f] using checked
    exact h.2
  have test : f.eval w = true := table_sound ok (by
    intro n hm
    have h : n ∉ f.atoms := by simpa [List.mem_eraseDups] using hm
    simp [w,h])
  have eq : f.eval w = f.eval v := agree f (fun a ha => by simp [w,ha])
  rw [eq] at test
  simpa [f,entailment,Formula.eval,conjunction_true hs] using test

theorem reify_sound {ns : Array Node} {ref : Nat} (q : Reified ns ref) (m : Replay.Model) :
    q.quoted.form.eval (bits m) = true ↔ Replay.Holds ns m ref := by
  rw [q.quoted.sound m]
  simp [Replay.Holds, q.found]

end Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.BooleanReplay
