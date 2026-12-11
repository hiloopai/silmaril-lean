module

public import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Whole.Inputs.Thms

public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Whole.Inputs.Proofs
open Core Elaboration Standard.Denotation.Whole
variable {P : Datatype.Adapter.Prepared} {t : Surface.Target} {s : Scope} {d : Surface.Decl}
  {w v : World} {p : Publication} {f : Extension w v}

theorem batch (i : Reconstruction.Whole.Installation (profile P t).install f s d p)
    (has : Development.installs f) (ok : (alignment P t).install i) :
    inputLaw Development.pinned (batchMeaning P t) i := by
  apply (union_iff i).mpr
  rcases ok with ⟨a, rfl, eq⟩ | ⟨b, rfl, eq⟩
  · exact ⟨fun _ => pinned_datatype a eq has, fun bad => (disjoint (q := a.plan) a.authorized bad).elim⟩
  · exact ⟨fun bad => (disjoint (q := b.plan) bad b.authorized).elim, fun _ => (pinned_iff b has).mpr eq⟩

end Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Whole.Inputs.Proofs
