module

public import Silmaril.Logic.Lem.CrossTarget.Replay.Defs
public import Silmaril.Logic.Lem.Classes.Adapter.History.Defs

/-! # Original class installations in the scheduled Lem program -/

@[expose] public section
namespace Silmaril.Logic.Lem.CrossTarget.Scheduled
open Elaboration

/-- Both sides of the cut come from the actual typed code. Delay the
suffix so inspecting other keys need not construct their renamings. -/
structure Site (finish : World) where
  before : World
  scope : Scope
  decl : Surface.Decl
  pub : Publication
  install : CheckedInstallation before scope decl pub
  provided : pub.provided scope before install.world
  later : Unit → Extension install.world finish

abbrev Site.after {v} (a : Site v) := a.install.world
def Site.job {v} (a : Site v) := Job.install a.scope a.decl a.pub
def Site.suffix {v} (a : Site v) := a.later ()
def Site.through {v} (a : Site v) := a.install.extension.comp a.suffix

def codeSites {w v js z} (tail : Extension v z) : Code w js v → List (Site z)
  | .done _ => []
  | @Code.install _ _ s d p _ i ok rest =>
    ⟨_, s, d, p, i, ok, fun _ => rest.extension.comp tail⟩ :: codeSites tail rest
  | .defn _ _ _ _ rest | .claim _ rest => codeSites tail rest

def sites {t reg w fs out v} : Files t reg w fs out v → List (Site v)
  | .nil .. => []
  | .cons a tail => codeSites tail.extension a.code ++ sites tail

variable {t : Surface.Target} {ss : Sources} {d : Spine t ss} {k : Key}

theorem Site.rules (a : Site d.world) : a.before.rules = some d.policy :=
  a.through.rules_eq.symm.trans d.development.files.extension.rules_eq

theorem Site.types (a : Site d.world) : a.before.types = d.types :=
  a.through.types_eq.symm.trans d.development.files.extension.types_eq

def Site.prior (a : Site d.world) : Classes.Adapter.Inventory :=
  Classes.Adapter.inventory (d.classes.readNotes a.rules) a.scope.visible

def Site.post (a : Site d.world) : Classes.Adapter.Inventory :=
  Classes.Adapter.inventory (d.classes.readNotes (a.install.extension.rules_eq.trans a.rules)) a.scope.visible

/-- The job introduces this class qualification and actual symbol.
Compare full qualifications and grouping notes, including empty prefixes. -/
structure Origin (d : Spine t ss) (k : Key) where
  site : Site d.world
  scheduled : site ∈ sites d.development.files
  publishes : k ∈ site.pub.values.map site.scope.key
  q : Classes.Qualified
  valid : q.Valid
  newNote : site.prior.context.qualified.lookup k = none
  recorded : site.post.context.qualified.lookup k = some q
  retained : d.finalInventory.context.qualified.lookup k = some q
  grouped : d.finalInventory.context.inferred.lookup k = site.post.context.inferred.lookup k
  symbol : site.after.frag.Const q.lower
  found : site.after.lookup k = some ⟨_, symbol⟩

def Origin.final (a : Origin d k) : d.world.frag.Const a.q.lower :=
  a.site.suffix.hom _ a.symbol

def origin? (d : Spine t ss) (k : Key) : Option (Origin d k) := do
  let final := d.finalInventory.context
  match h : final.qualified.lookup k with
  | none => none
  | some q =>
    if ok : q.Valid then
      (sites d.development.files).attach.findSome? fun ⟨a, ha⟩ => do
        if pub : k ∈ a.pub.values.map a.scope.key then
          let post := a.post.context
          if notes : a.prior.context.qualified.lookup k = none ∧ post.qualified.lookup k = some q ∧
              final.inferred.lookup k = post.inferred.lookup k then
            let some ⟨c, hc⟩ := Classes.Link.qualified? a.after k q | none
            return ⟨a, ha, pub, q, ok, notes.1, notes.2.1, h, notes.2.2, c, hc⟩
          else none
        else none
    else none

end Silmaril.Logic.Lem.CrossTarget.Scheduled
