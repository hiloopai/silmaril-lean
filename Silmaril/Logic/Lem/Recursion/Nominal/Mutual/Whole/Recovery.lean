module

public import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Whole.Models
public import Silmaril.Logic.Lem.Reconstruction.Whole.Thms

/-! # Recovering a chosen nominal installation from a linked job -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Whole
open Core Elaboration
variable {P : Datatype.Adapter.Prepared} {t : Surface.Target} {s : Scope} {d : Surface.Decl}
  {w v : World} {p : Publication} {f : Extension w v}
  {r : Elaboration.Rules} {want : Elaboration.Key → Bool}
  {D : TypeModel} {fs : List Surface.File} {dev : DevelopmentWith r D fs} {k : Elaboration.Key}

/-- Exactly the recursive jobs controlled by Written.Owns for which
the caller requested original-source equations. -/
def Requested (want : Elaboration.Key → Bool) (s : Scope) (d : Surface.Decl) (p : Publication) : Prop :=
  (∃ ts bs, d.val = .value (.recursive ts bs)) ∧ p.schemeKeys ≠ [] ∧ (p.values.map s.key).any want

def Ready (P : Datatype.Adapter.Prepared) (t : Surface.Target) (f : Extension w v)
    (s : Scope) (d : Surface.Decl) (p : Publication) : Prop :=
  ∃ x : Reconstruction.Whole.Installation (contract P t) f s d p, Matches P t x

theorem ready_iff : Ready P t f s d p ↔ Nonempty (Group P t f s d p) :=
  ⟨fun ⟨_, g, _⟩ => ⟨g⟩, fun ⟨g⟩ => ⟨g.installation, g.matches⟩⟩

theorem covered_iff : Reconstruction.Whole.Covered (contract P t) f s d p ↔ Ready P t f s d p := by
  rw [Reconstruction.Whole.covered_iff, ready_iff]
  exact ⟨fun ⟨x⟩ => x.authorized.elim fun g _ => ⟨g⟩, fun ⟨g⟩ => ⟨g.installation⟩⟩

/-- The same trees can witness either side of a union, without
changing the source plan or requiring a law of the other component. -/
theorem Ready.include {C : Reconstruction.Whole.Contract} (h : Ready P t f s d p)
    (inc : ∀ q, contract P t f s d p q → C f s d p q) :
    ∃ x : Reconstruction.Whole.Installation C f s d p, Matches P t x := by
  obtain ⟨a, g, eq, ts⟩ := h
  exact ⟨⟨a.plan, inc _ a.authorized, a.trees⟩, g, eq, ts⟩

/-- Keep the original step and its continuation separate. -/
structure Linked (l : Mutual.Site dev k) (P : Datatype.Adapter.Prepared) where
  before : World
  job : CheckedInstallation before l.scope ⟨l.loc, l.node⟩ l.pub
  later : Extension job.world dev.world
  group : Group P r.target job.extension l.scope ⟨l.loc, l.node⟩ l.pub
  index : group.layout.family.Id
  key : group.layout.family.key l.scope index = k

end Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Whole
