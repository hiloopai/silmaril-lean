module

public import Silmaril.Logic.Lem.Recursion.Source.Written.Inputs.Addition

public section
namespace Silmaril.Logic.Lem.Recursion.Source.Written.Inputs.Proofs
open Core Elaboration Development
variable {w : World} {v : Elaboration.Frame} {F : Fragment} {k : Elaboration.Key}

/-- A fresh value with a saved definition cannot come from a
primitive batch. Notes on a batch do not change this fact. -/
theorem no_batch (names : Elaboration.Key → Option (Entry F)) (M : @Model w.types F)
    (old : w.lookup k = none) : (w.batchAt names M w.bodyAt k).isSome = false := by
  have none : w.bodyAt k = none := by
    cases h : w.bodyAt k with
    | none => rfl
    | some b => cases old.symm.trans b.found
  unfold World.batchAt
  split <;> simp [none]

@[expose] def Saved (v : Elaboration.Frame) (k : Elaboration.Key) (N : Interpretation v.frag) :=
  letI := N.types
  ∀ u, v.bodyAt k = some u → N.terms _ u.sym = u.term.value N.terms

theorem saved {z : World} {e : Extension w z} (free : w.lookup k = none)
    {P : InstallPolicy} {C} {N : Interpretation z.frag} (ok : N ∈ (follow P e C).admitted) :
    Saved z.frame k N := fun u hu => Lem.Standard.Denotation.stored P e C free u.found ⟨u, hu, rfl⟩ ok

variable {sc : Scheme} (u : Elaboration.Body w.frag sc)

theorem definition (N : Interpretation (w.frag.sum (Elaboration.single sc)))
    (f : Hom w.frag (w.frag.sum (Elaboration.single sc)))
    (added : Added w (Spine.extendFrame w.frame k sc u) f k)
    (law : Saved (Spine.extendFrame w.frame k sc u) k N) :
    letI := N.types
    N.terms _ (.inr .fresh) = u.value (N.terms.reduct f) := by
  let _ := N.types
  obtain ⟨_, _, ty, slot, eq⟩ := added
  have sig : sc = ty := Option.some.inj ((congrArg (Option.map Sigma.fst) (ite_eq_left rfl)).symm.trans slot)
  cases sig
  have he : f = Hom.left := eq_of_heq eq
  subst f
  have h := law _ (dite_eq_left rfl)
  exact h.trans (funext fun δ => Term.eval_map Hom.left N.terms δ u (emptyEnv δ))

end Silmaril.Logic.Lem.Recursion.Source.Written.Inputs.Proofs
