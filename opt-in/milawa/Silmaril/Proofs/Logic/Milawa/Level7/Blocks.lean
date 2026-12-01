module

public import Silmaril.Logic.Milawa.Level7.Blocks.Defs
public import Silmaril.Logic.Milawa.Staged.Defs
import Silmaril.Logic.Milawa.Level2.Dag.Thms

public section

namespace Silmaril.Milawa.Level7.Blocks.Proofs

private abbrev Available (ctx : Context) (formulas : List Formula) : Prop :=
  ∀ f ∈ formulas, BaselineDerivable ctx f

private theorem resolve_derivable {ctx : Context} {prior : Array Formula} (valid : Available ctx prior.toList)
    {ids : List Nat} {values : List Formula} (resolved : resolve prior ids = some values) :
    Available ctx values := by
  induction ids generalizing values with
  | nil => simp [resolve] at resolved; subst values; simp [Available]
  | cons index ids ih =>
    simp only [resolve, List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at resolved
    obtain ⟨formula, found, tail, rest, rfl⟩ := resolved
    intro f mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact valid f (List.mem_of_getElem? (by simpa using found))
    · exact ih rest f mem

private theorem local_derivable {ctx : Context} {prior : Array Formula} {block : Block}
    {values : List Formula} (valid : Available ctx prior.toList)
    (accepted : checkLocal ctx prior block = some values) : Available ctx values := by
  simp only [checkLocal, bind, Option.bind_eq_some_iff] at accepted
  obtain ⟨inputs, resolved, _, _, accepted⟩ := accepted
  split at accepted
  · contradiction
  · exact Level2.Dag.derivableFrom (inputs := inputs.toArray)
      (by simpa using resolve_derivable valid resolved) accepted

private theorem step_derivable {ctx : Context} {original : Level7.Proof} {source : Recipes}
    {prior next : Prefix} {stop : Nat} (valid : Available ctx prior.formulas.toList)
    (accepted : step ctx original source prior stop = some next) : Available ctx next.formulas.toList := by
  simp only [step, bind, Option.bind_eq_some_iff] at accepted
  obtain ⟨_, _, values, checked, accepted⟩ := accepted
  split at accepted
  · cases accepted
    intro f mem
    simp only [Array.toList_append, List.mem_append] at mem
    exact mem.elim (valid f) (local_derivable valid checked f)
  · contradiction

private theorem run_derivable {ctx : Context} {original : Level7.Proof} {source : Recipes}
    {values : List Formula} {blockSize : Nat} (fuel : Nat) {prior : Prefix}
    (valid : Available ctx prior.formulas.toList)
    (accepted : run ctx original source blockSize fuel prior = some values) : Available ctx values := by
  induction fuel generalizing prior with
  | zero => simp [run] at accepted
  | succ fuel ih =>
    simp only [run] at accepted
    split at accepted
    · split at accepted
      · exact resolve_derivable valid accepted
      · contradiction
    · simp only [bind, Option.bind_eq_some_iff] at accepted
      obtain ⟨next, advanced, result⟩ := accepted
      exact ih (step_derivable valid advanced) result

theorem checked {ctx : Context} {proof : Level7.Proof} {source : Recipes}
    {values : List Formula} {blockSize : Nat} (accepted : check ctx proof source blockSize = some values) :
    proof.inherited.dag.claims = some values ∧ ∀ f ∈ values, BaselineDerivable ctx f := by
  simp only [check] at accepted
  split at accepted
  · contradiction
  · simp only [bind, Option.bind_eq_some_iff] at accepted
    obtain ⟨claims, original, _, result, accepted⟩ := accepted
    split at accepted
    · rename_i same
      cases accepted
      rw [← same] at original
      exact ⟨original, run_derivable _ (by simp [Available]) result⟩
    · contradiction

end Silmaril.Milawa.Level7.Blocks.Proofs
