module

public import Silmaril.Logic.Lem.CrossTarget.Scheduled.Thms
import Silmaril.Proofs.Logic.Lem.CrossTarget.Scheduled.Indexed

/-! # Identity of an indexed instance tree after linking -/

public section
namespace Silmaril.Logic.Lem
open Core Classes Classes.Grouping

/-- Signature transport alone preserves the whole ordered choice. -/
theorem Classes.Grouping.Choice.map {F G : Fragment} {n : Nat} {g : Goal n} {xs : List (Entry F)}
    {shape : Ty n} {p : Evidence F g} (h : Choice xs shape p) (f : Hom F G) :
    Choice (xs.map (Entry.map f)) shape (p.map f) :=
  CrossTarget.Scheduled.Proofs.mapChoice f h

namespace CrossTarget.Scheduled

/-- Re-selection at the same source key retains the entire Core evidence
exactly when no node is preempted in the final indexed search. A previously
blocked supplier can become viable through a later prerequisite. -/
theorem Site.grouped_iff {t ss} {d : Spine t ss} (a : Site d.world) {n : Nat} {g : Goal n}
    {xs ys ks ts shape}
    (before : Adapter.Installed a.before a.prior.context.factories xs)
    (after : Adapter.Installed d.world d.finalInventory.context.factories ys)
    (l : Table xs ks) (r : Table ys ts) {p : Evidence a.before.frag g}
    {e : Evidence (origins a.before.frag) ⟨g.cls, shape⟩} (h : Selected ks e) (restore : Restores e p) :
    Choice ys shape (p.map a.through.hom) ↔
      ¬ Shadowed ts (e.map (G := origins d.world.frag) (fun _ => Entry.map a.through.hom)) :=
  Proofs.grouped_iff a before after l r h restore

end CrossTarget.Scheduled
end Silmaril.Logic.Lem
