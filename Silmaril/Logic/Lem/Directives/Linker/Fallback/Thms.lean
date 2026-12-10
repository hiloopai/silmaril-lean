module

public import Silmaril.Logic.Lem.Directives.Linker.Fallback.Defs
public import Silmaril.Logic.Lem.Directives.Linker.Thms
import Silmaril.Proofs.Logic.Lem.Directives.Linker.Fallback.Source

/-! # Equations for selected Lem inlines overriding unavailable defaults -/

public section
namespace Silmaril.Logic.Lem.Directives.Linker.Fallback
open Core Elaboration

variable {t : Surface.Target} {r : Rules} {D : TypeModel} {inputs : List Surface.File}
  {k : Key} {a : Bare} {o : Override}

/-- Exact selection by explicit target, primary name and sibling position. -/
theorem following_iff {ds} : (following t a ds).map Subtype.val = some o ↔ Follows t a o ds :=
  Proofs.following_iff

theorem Defers.frame_eq {w s d p v} (h : Defers t w s d p v) : v = w := by cases h; rfl

/-- For a fresh primary, a realized bare inline must publish its name.
This distinguishes implementation from deferral at the original job. -/
theorem fresh_values {v s p} (h : Realized t s a.node p v)
    (primary : a.name.val ∉ s.aliases) (new : a.name.val ∉ s.defined) :
    p.values = [a.name.val] :=
  Proofs.fresh_values h primary new

/-- Adding this policy preserves inversion for every other source form,
including representations and ASCII declarations. -/
theorem accounts_other {d} (other : ∀ a : Bare, d ≠ a.node) : Accounts t (rules t) d := by
  refine ⟨fun h => ?_, False.elim⟩
  change Defers t _ _ d _ _ at h
  cases h; exact (other _ rfl).elim

/-- This policy cannot handle a selected specific inline itself. -/
theorem accounts : Accounts t (rules t) o.node :=
  accounts_other (by intro _ h; cases h)

/-- At an adjacent pair the second declaration has its own checked
equation. Either the first also has an equation, or the override
implements the precise scheme promised at the type-only default. -/
theorem linked_pair (b : DevelopmentWith ((rules r.target).union r rfl) D inputs)
    (pair : Pair r.target inputs k a o) (on : selected r.target .all)
    (left : Accounts r.target r a.node) (right : Accounts r.target r o.node) :
    ∃ s p q, s.path = k ∧ Realized r.target (s.install p a.node) o.node q b.world ∧
      (Realized r.target s a.node p b.world ∨
        (p = annotateKey (s.key a.name.val) ∧ Implements b.world s a o)) :=
  Proofs.linked_pair b pair on left right

/-- The override is a job from the same block, immediately after this
particular installation. No assumption about either installation policy. -/
theorem next_job {reg w s p l} (b : Build t reg w inputs)
    (job : Job.install s ⟨l, a.node⟩ p ∈ b.files.jobs) (pair : Follows t a o s.remaining) :
    ∃ m q, Site t inputs s l a m o ∧
      Job.install (s.install p a.node) ⟨m, o.node⟩ q ∈ b.files.jobs :=
  Proofs.next_job b job pair

/-- Invert the policy at an individual job, retaining its scope, both
original spans and the equation for the full instantiated scheme. -/
theorem linked_site {s p l} (b : DevelopmentWith ((rules r.target).union r rfl) D inputs)
    (job : Job.install s ⟨l, a.node⟩ p ∈ b.files.jobs) (on : selected r.target .all)
    (left : Accounts r.target r a.node)
    (right : ∀ m o, Site r.target inputs s l a m o → Accounts r.target r o.node) :
    Realized r.target s a.node p b.world ∨ Discharged b s l a p :=
  Proofs.linked_site b job on left right

/-- Start from an original declaration in any file or nested module. -/
theorem linked_bare (b : DevelopmentWith ((rules r.target).union r rfl) D inputs)
    (src : InSources inputs k a.node) (on : selected r.target .all)
    (left : Accounts r.target r a.node)
    (right : ∀ s l m o, s.path = k → Site r.target inputs s l a m o → Accounts r.target r o.node) :
    ∃ s l p, s.path = k ∧ Job.install s ⟨l, a.node⟩ p ∈ b.files.jobs ∧
      (Realized r.target s a.node p b.world ∨ Discharged b s l a p) := by
  obtain ⟨s, l, p, path, _, job⟩ := b.adaptedJob src on rfl
  exact ⟨s, l, p, path, job, linked_site b job on left (fun m o => right s l m o path)⟩

/-- The unavailable and directive rules discharge all coverage premises. -/
theorem linked (b : DevelopmentWith
      ((rules t).union ((Unavailable.rules t).union (Linker.rules t) rfl) rfl) D inputs)
    (src : InSources inputs k a.node) (on : selected t .all) :
    ∃ s l p, s.path = k ∧ Job.install s ⟨l, a.node⟩ p ∈ b.files.jobs ∧
      (Realized t s a.node p b.world ∨ Discharged b s l a p) :=
  linked_bare (r := (Unavailable.rules t).union (Linker.rules t) rfl) b src on
    ((Accounts.unavailable (t := t) (node := a.node) on).union .self rfl)
    (fun _ _ _ o _ h => (Accounts.unavailable (t := t) (node := o.node) h.selected.1).union .self rfl)

end Silmaril.Logic.Lem.Directives.Linker.Fallback
