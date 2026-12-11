module

public import Silmaril.Logic.Lem.CrossTarget.Scheduled.Defs
public import Silmaril.Logic.Lem.Elaboration.Thms

/-! # Vary just the instance table at a scheduled Lem declaration -/

@[expose] public section
namespace Silmaril.Logic.Lem.CrossTarget.Scheduled
open Core Elaboration
open Classes.Adapter (Note)
variable {w v : World} {t : Surface.Target} {ss : Sources} {d : Spine t ss}

/-- Prefix the original log with just the later registrations, newest
first. No new method, alias, representation or signature enters. -/
def Site.additions (a : Site d.world) : List Note :=
  let ns := d.classNotes
  (ns.take (ns.length - (d.classes.readNotes a.rules).length)).filter (fun n => n.registration?.isSome)

def names (e : Extension w v) (ks : List Key) (k : Key) : Option (Entry v.frag) :=
  match w.lookup k with
  | some c => some (c.map e.hom)
  | none => if k ∈ ks then v.lookup k else none

def liftSaved (e : Extension w v) (ks : List Key) (k : Key) (b : SavedBody w.runtime w.lookup k) :
    SavedBody (v.runtimeAt e.types_eq) (names e ks) k :=
  letI := w.types
  b.map ⟨e.hom, e.runtime_reduct⟩ (by simp [names, b.found, Entry.map])

def observed (v : World) {D} (h : v.types = D) : Observe (v.runtimeAt h) :=
  match D, h with | _, rfl => v.observe

/-- Keep original canonical bindings, groupings, saved and preferred
expansions, basis and numeric families. Only a whitelisted new factory
may use final lookup. Terms are in the final signature throughout. -/
def liftWorld (e : Extension w v) (ks : List Key) : World where
  frag := v.frag
  symbolEq := v.symbolEq
  data := w.data.comp e.hom
  lists := w.lists.comp e.hom
  lookup := names e ks
  model := v.model
  types := w.types
  runtime := v.runtimeAt e.types_eq
  observe := observed v e.types_eq
  rules := w.rules
  notes := w.notes
  inferred := w.inferred
  families := mapFamilies e.hom w.families
  bodyAt k := (w.bodyAt k).map (liftSaved e ks k)
  inlineAt k := (w.inlineAt k).map (liftSaved e ks k)
  dataLaw h := (congrArg (@Model.reduct w.types _ _ w.data) e.runtime_reduct).trans (w.dataLaw h)
  listsLaw h := (congrArg (@Model.reduct w.types _ _ w.lists) e.runtime_reduct).trans (w.listsLaw h)
  basis r hr :=
    letI := w.types
    includeThrough ⟨e.hom, e.runtime_reduct⟩ (w.basis r hr)

def Site.addedKeys (a : Site d.world) : List Key :=
  (a.additions.filterMap Note.registration?).map Prod.fst

def Site.updated (a : Site d.world) : World :=
  let w := liftWorld a.through a.addedKeys
  {w with notes := a.additions.map (d.classes.note a.rules) ++ a.before.notes}

def Site.latest (a : Site d.world) : Classes.Adapter.Inventory :=
  Classes.Adapter.inventory (d.classes.readNotes (w := a.updated) a.rules) a.scope.visible

end Silmaril.Logic.Lem.CrossTarget.Scheduled
