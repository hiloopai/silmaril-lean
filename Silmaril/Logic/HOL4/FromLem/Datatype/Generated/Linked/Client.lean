module

public import Silmaril.Logic.HOL4.FromLem.Datatype.Generated.Linked.Thms
public import Silmaril.Logic.HOL4.FromLem.Mapping.Source

/-! # Named clients of generated HOL4 constructors

The client signature records observations with their qualified names
and types. It has no equations of its own. Expand a model of these
observations along the introduction of the fresh constructors. -/

public section

namespace Silmaril.Logic.HOL4.FromLem.Datatype.Generated.Published

open Lem

variable {O : TypeOps} {B : Library O} {S : Signature O} {p : Mapping.Plan}
  {k : Lem.Datatype.Adapter.Schema} {thy old ss} {d : Lem.Standard.Linked .hol ss}
  (q : Published d k B thy old p S) (client : Mapping.Plan)

private theorem parent (w : Elaboration.World) (sep : B.Separated) :
    letI := w.types
    ∃ M : Model S, Standard B M.families ∧
      Agrees (Mapping.link client w B S) (w.runtime.reduct (Mapping.forget client w B S)) M := by
  obtain ⟨F, std⟩ := realize_types sep w.types
  obtain ⟨M, e, ok⟩ := realize std (Mapping.link_injective client w B S)
    (@Core.Model.reduct w.types _ _ (Mapping.forget client w B S) w.runtime)
  exact ⟨M, e.symm ▸ std, ok⟩

/-- The two interpretations in a common type vocabulary. -/
structure Joint (N : Model q.intro.target) : Prop where
  standard : @Standard O d.development.world.types B N.families
  constructors : ∀ σ, Implements q.intro.bindings q.exported.layout N σ
  observations :
    let w := d.development.world
    letI := w.types
    Agrees (Mapping.link client w B S) (w.runtime.reduct (Mapping.forget client w B S))
      (N.reduct q.intro.inclusion)

/-- Choose a single interpretation of the visible client symbols at
all instances and of all the generated constructors. A previously
fixed library interpretation instead needs its own agreement proof. -/
theorem withClient (sep : B.Separated) : ∃ N : Model q.intro.target, Joint q client N := by
  obtain ⟨M, std, ok⟩ := parent (S := S) client d.development.world sep
  obtain ⟨N, eq, ctors, _⟩ := q.expands M std
  exact ⟨N, (congrArg Model.families eq).symm ▸ std, ctors, eq.symm ▸ ok⟩

/-- Any standard expansion that agrees at the occurrences of the
annotated claim preserves and reflects that claim in the sorted kernel. -/
theorem client_iff (N : Model q.intro.target) (std : @Standard O d.development.world.types B N.families)
    {c : Elaboration.Claim d.development.world} (u : Mapping.Annotated client B S c.term)
    (ok : Mapping.Compatible d.development.world.runtime (N.reduct q.intro.inclusion) Fin.elim0 u) :
    (kernelRoom O).Sat (.mk N.toKernel) ((closed (Mapping.link client _ B S) u.val).subst Fin.elim0).lower ↔
      c.run = true := by
  erw [← Term.lower_map _ q.intro.inclusion, sat_lower, Model.restrict_toKernel]
  apply ((corridor q.intro.inclusion).sat (.mk N) _).trans
  exact iff_of_eq (congrArg (· = true) (Mapping.claim_run client B S c u _ std ok))

end Silmaril.Logic.HOL4.FromLem.Datatype.Generated.Published
