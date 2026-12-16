module

public import Silmaril.SSA.HoareTransport.Coverage
public import Silmaril.SSA.TypedHoare.ReleaseAcquire.Thms

public section

namespace Silmaril.SSA.HoareTransport.Proofs

open _root_.SSA _root_.SSA.Nom _root_.SSA.DeadlockOutcomes
open Logic.Hoare.Typed Logic.Hoare.Transport TypedHoare
open SeparationInstitution.ReleaseAcquire (CertifiedOn)
open scoped Pointwise

variable {A : Type} [DecidableEq A] [Infinite A]
  (F : Frontend (Concurrent.Region (Std.thr A))) {i : F.program.Input} {o : F.program.Output}
  {p : Set ((Std.model A).env (F.context i) × Heap A)} {r : F.program.Code i o}
  {q : (Std.model A).env (F.context i) → Set ((Std.model A).lab (F.exits o) × Heap A)}

/-- The full postcondition has empty support. Keep each existing
representative and its exterior frame; no support of q is needed. -/
theorem partial_univ (h : PartialCorrectness (Concurrent.logic F) p r q) :
    PartialCorrectness (Concurrent.logic F) p r (fun _ => Set.univ) := by
  refine (Concurrent.partial_iff F).mpr fun γ => triple_iff.mpr fun a ha g w hj y hy => ?_
  rcases triple_iff.mp ((Concurrent.partial_iff F).mp h γ) a ha g w hj hy with e | e | ok
  · exact .inl e
  · exact .inr (.inl e)
  obtain ⟨B, x, k, v, e, disj, _, j, _⟩ := ok
  exact .inr (.inr ⟨B, x, k, v, e, disj,
    ⟨∅, fun _ _ => Set.smul_set_univ, Finset.disjoint_empty_right _⟩, j, Set.mem_univ _⟩)

end Silmaril.SSA.HoareTransport.Proofs
