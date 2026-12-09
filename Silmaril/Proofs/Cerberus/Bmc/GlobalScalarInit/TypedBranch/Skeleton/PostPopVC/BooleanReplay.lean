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

private theorem negConst_eval (x : Formula) (v : SE → Bool) :
    (negConst x).eval v = !(x.eval v) := by cases x <;> simp [negConst,eval]

private theorem conjConst_eval (x y : Formula) (v : SE → Bool) :
    (conjConst x y).eval v = (x.eval v && y.eval v) := by
  cases x <;> cases y <;> simp [conjConst, eval]

private theorem disjConst_eval (x y : Formula) (v : SE → Bool) :
    (disjConst x y).eval v = (x.eval v || y.eval v) := by
  cases x <;> cases y <;> simp [disjConst, eval]

private theorem iffConst_eval (x y : Formula) (v : SE → Bool) :
    (iffConst x y).eval v = (x.eval v == y.eval v) := by
  cases x <;> cases y <;> simp [iffConst, negConst_eval, eval] <;>
    split <;> simp_all [eval]

private theorem restrict_eval (a : Formula) (f : Formula) (v : SE → Bool) :
    (restrict a (a.eval v) f).eval v = f.eval v := by
  induction f <;> rw [restrict] <;> split
  all_goals first
    | (rename_i h; simp only [← h]; split <;> simp_all [eval])
    | simp [negConst_eval,conjConst_eval,disjConst_eval,iffConst_eval,eval, *]

private theorem splitCheck_sound (pick : Formula → Option Formula) (n : Nat) (f : Formula) (v : SE → Bool)
    (ok : (splitCheck pick n f).isSome = true) : f.eval v = true := by
  induction n using Nat.strong_induction_on generalizing f with
  | ind n ih =>
    cases n with
    | zero => simp [splitCheck] at ok
    | succ n =>
      simp only [splitCheck] at ok
      split at ok
      next ht => cases f <;> simp_all [isTruth,eval]
      next =>
        cases ha : pick f with
        | none => simp [ha] at ok
        | some a =>
          cases hl : splitCheck pick n (restrict a false f) with
          | none => simp [ha,hl] at ok
          | some left =>
            have lo := ih n (by omega) (restrict a false f) (by simp [hl])
            have hi := ih (min n left) (by omega) (restrict a true f) (by simpa [ha,hl] using ok)
            rw [← restrict_eval a f v]
            cases a.eval v
            · exact lo
            · exact hi

theorem checkSplit_sound {ps : List Formula} {q : Formula} {v : SE → Bool}
    (checked : checkSplit ps q = true) (hs : ∀ p ∈ ps, p.eval v = true) : q.eval v = true := by
  let f := restrict .truth true (entailment ps q)
  have h : (entailment ps q).eval v = true := by
    rcases Bool.or_eq_true_iff.mp checked with h | h
    · have h' : f.eval v = true := (Bool.or_eq_true_iff.mp h).elim
        (splitCheck_sound splitOn 2048 f v) (splitCheck_sound pickLast 2048 f v)
      change (restrict .truth true (entailment ps q)).eval v = true at h'
      rwa [show true = Formula.truth.eval v from rfl, restrict_eval] at h'
    · exact splitCheck_sound pickShared 2048 (entailment ps q) v h
  simpa [entailment,Formula.eval,conjunction_true hs] using h

theorem reify_sound {ns : Array Node} {ref : Nat} (q : Reified ns ref) (m : Replay.Model) :
    q.quoted.form.eval (bits m) = true ↔ Replay.Holds ns m ref := by
  rw [q.quoted.sound m]
  simp [Replay.Holds, q.found]

end Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.BooleanReplay
