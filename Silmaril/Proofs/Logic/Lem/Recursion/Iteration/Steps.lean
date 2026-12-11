module

public import Silmaril.Logic.Lem.Recursion.Iteration.Terms
import Silmaril.Logic.Lem.Recursion.Iteration.Thms

public section
namespace Silmaril.Logic.Lem.Recursion.Iteration.Proofs
open Core Indreln.Binders Directives.Linker
variable {I : TypeModel} {F : Fragment} {n : Nat} {d a : Ty n}
  (p : Kernel F d a) (M : Model F) (g : Hom Data.fragment F) (hd : M.reduct g = Data.model)
  (δ : TyEnv n) (dm : Val δ d) (f : Val δ (endo a)) (x : Val δ a)

private theorem pullB (h : Val δ (countdown a)) (j : Nat) :
    keepB.pull (((((((emptyEnv δ).push (a := .nat) j).push h).push dm).push (a := .nat) (j+1)).push f).push x) =
      (((emptyEnv δ).push dm).push f).push x := by
  funext i
  exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun u => u.elim0)) i

private theorem pullU (h : Val δ (iter a)) :
    keepU.pull (((((emptyEnv δ).push h).push dm).push f).push x) =
      (((emptyEnv δ).push dm).push f).push x := by
  funext i
  exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun u => u.elim0)) i

include hd in
theorem validateB (z : Base F d (countdown a)) (c : More F d a)
    (hz : beta z = zero) (hc : beta c = p.succ g) :
    (Arms.bounded z c).Validates M p := by
  intro δ dm h
  funext j f x
  cases j with
  | zero =>
    change small M δ dm z h (0 : Nat) f x = x
    unfold small
    rw [← eval_beta, hz]
    rfl
  | succ j =>
    change large M δ dm c h j f x = _
    unfold large
    rw [← eval_beta, hc]
    simp only [Kernel.succ, Term.eval, Term.eval_map, hd, eval_rename]
    erw [pullB]
    rfl

include hd in
theorem validateU (t : Base F d (iter a)) (ht : beta t = p.body g) :
    (Arms.unbounded t).Validates M p := by
  intro δ dm h
  funext f x
  change small M δ dm t h f x = _
  unfold small
  rw [← eval_beta, ht]
  simp only [Kernel.body, Term.eval, Term.eval_map, hd, eval_rename]
  erw [pullU]
  rfl

theorem valid {k : Kind} (e : Arms F d a k) (s : k.Supply) (ok : e.Validates M p) :
    e.Valid (M.sum (p.table M s)) := by
  intro δ dm
  change p.solution M δ dm k s = e.unfold M δ dm (p.solution M δ dm k s)
  rw [ok]
  cases k
  · funext j f x
    cases j <;> rfl
  · funext f x
    exact (p.loop M δ dm f).uniform s (a.denote δ).point x

end Silmaril.Logic.Lem.Recursion.Iteration.Proofs
