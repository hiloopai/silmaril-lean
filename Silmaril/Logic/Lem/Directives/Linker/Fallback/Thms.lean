module

public import Silmaril.Logic.Lem.Directives.Linker.Fallback.Defs
public import Silmaril.Logic.Lem.Directives.Linker.Thms
import Silmaril.Proofs.Logic.Lem.Directives.Linker.Fallback.Source

/-! # Equations for selected Lem inlines overriding unavailable defaults -/

public section
namespace Silmaril.Logic.Lem.Directives.Linker.Fallback
open Core Elaboration

variable {t : Surface.Target} {r : Rules} {D : TypeModel} {fs inputs : List Surface.File}
  {k : Key} {a : Bare} {o : Override}

theorem Defers.frame_eq {w s d p v} (h : Defers t fs w s d p v) : v = w := by cases h; rfl

/-- This policy cannot handle a selected specific inline itself. -/
theorem accounts : Accounts t (rules t fs) o.node :=
  ⟨fun h => (Proofs.accounts h).elim, False.elim⟩

/-- At an adjacent pair the second declaration has its own checked
equation. Either the first also has an equation, or the override
implements the precise scheme promised at the type-only default. -/
theorem linked_pair (b : DevelopmentWith ((rules r.target fs).union r rfl) D inputs)
    (pair : Pair r.target inputs k a o) (on : selected r.target .all)
    (left : Accounts r.target r a.node) (right : Accounts r.target r o.node) :
    ∃ s p q, s.path = k ∧ Realized r.target (s.install p a.node) o.node q b.world ∧
      (Realized r.target s a.node p b.world ∨
        (p = annotateKey (s.key a.name.val) ∧ Implements b.world s a o)) :=
  Proofs.linked_pair b pair on left right

/-- Start from a single unrestricted source declaration. The second
case recovers the original adjacent override and its symbol equation.
The search inputs must belong to the development, as after linkAfter. -/
theorem linked_bare (b : DevelopmentWith ((rules r.target fs).union r rfl) D inputs)
    (sub : fs ⊆ inputs) (src : InSources inputs k a.node) (on : selected r.target .all)
    (left : Accounts r.target r a.node)
    (right : ∀ o, Pair r.target inputs k a o → Accounts r.target r o.node) :
    (∃ s p, s.path = k ∧ Realized r.target s a.node p b.world) ∨
      ∃ s o, s.path = k ∧ Pair r.target inputs k a o ∧ Implements b.world s a o :=
  Proofs.linked_bare b sub src on left right

/-- The unavailable and directive rules discharge all coverage premises. -/
theorem linked (b : DevelopmentWith
      ((rules t fs).union ((Unavailable.rules t).union (Linker.rules t) rfl) rfl) D inputs)
    (sub : fs ⊆ inputs) (src : InSources inputs k a.node) (on : selected t .all) :
    (∃ s p, s.path = k ∧ Realized t s a.node p b.world) ∨
      ∃ s o, s.path = k ∧ Pair t inputs k a o ∧ Implements b.world s a o :=
  linked_bare (r := (Unavailable.rules t).union (Linker.rules t) rfl) b sub src on
    ((Accounts.unavailable (t := t) (node := a.node) on).union .self rfl)
    (fun o h => (Accounts.unavailable (t := t) (node := o.node) h.1.1).union .self rfl)

end Silmaril.Logic.Lem.Directives.Linker.Fallback
