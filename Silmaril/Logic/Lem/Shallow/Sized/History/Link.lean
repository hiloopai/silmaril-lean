module

public import Silmaril.Logic.Lem.Shallow.Sized.History.Defs
import all Silmaril.Logic.Lem.Shallow.Sized.Check

/-! # Plan original files and compile fixed jobs with the same Standard hooks -/

@[expose] public section
namespace Silmaril.Logic.Lem.Shallow.Sized.History
open Elaboration

variable {t : Surface.Target} {reg out : Registry} {w v : World}
  {f : Surface.File} {fs : List Surface.File} {hooks : Hooks w.rules w.types}

def Route.full? {xs ys} : Route xs ys → Option (PLift (ys = xs))
  | .done => some ⟨rfl⟩
  | .family .. => none
  | .keep _ r => r.full?.map fun eq => ⟨congrArg (List.cons _) eq.down⟩

/-- If a name restriction applies, require and inspect the complete
ordinary code. An omitted matrix must never evade a name check. -/
def Names {s : Scope} (tr : Traced t s f.decls) (rules : NameRestriction.Table)
    {js} (code : Code w js v) : Prop :=
  rules ≠ [] → ∃ eq : js = tr.selected.val.2,
    NameRestriction.CodeOK rules (eq ▸ code) ∧
    NameRestriction.Inspected t rules tr.selected.val.2 v s f.decls tr.selected.val.1

def inspect {s : Scope} (tr : Traced t s f.decls) (rs : NameRestriction.Table)
    {js} (path : Route tr.selected.val.2 js) (code : Code w js v) (h : Hooks w.rules w.types) :
    Check (PLift (Names tr rs code)) :=
  if empty : rs = [] then .ok ⟨fun g => (g empty).elim⟩
  else match path.full? with
  | none => reject (origin f) "name restrictions on size-polymorphic claims are unsupported"
  | some eq => (NameRestriction.inspect rs (fileBudget f) h (eq.down ▸ code) tr.trace).map
      fun ok => ⟨fun g => ⟨eq.down, ok.down g⟩⟩

structure CheckedFile (t : Surface.Target) (reg : Registry) (w : World) (hooks : Hooks w.rules w.types)
    (f : Surface.File) (v : World) where
  name : String
  named : moduleName f = some name
  fresh : reg.lookup name = none
  ready : Ready reg f
  trace : Traced t (fileScope reg w f name) f.decls
  planned : traceLayout hooks.plan t (origin f) (fileBudget f) (fileScope reg w f name) f.decls = .ok trace
  ordinary : List Job
  path : Route trace.selected.val.2 ordinary
  code : Code w ordinary v
  compiled : compileWith (fileBudget f) w hooks ordinary = .ok ⟨v, code⟩
  names : Names trace (nameRules reg f trace.selected.val.2) code
  goals : List (Goal v)
  placed : goals.map Goal.site = path.sites code
  checked : fill (fileBudget f) (path.sites code) = .ok ⟨goals, placed⟩

abbrev CheckedFile.jobs (a : CheckedFile t reg w hooks f v) := a.trace.selected.val.2

def CheckedFile.register (a : CheckedFile t reg w hooks f v) : Registry :=
  let scope := a.trace.selected.val.1
  (a.name, ⟨scope.exports, accessible reg scope.requests, a.jobs.flatMap NameRestriction.introduced⟩) :: reg

def check (t : Surface.Target) (reg : Registry) (w : World) (h : Hooks w.rules w.types)
    (f : Surface.File) (ready : Ready reg f) : Check (Σ v, CheckedFile t reg w h f v) :=
  match named : moduleName f with
  | none => reject (origin f) "invalid Lem module filename"
  | some name =>
    if fresh : reg.lookup name = none then
      match plan : traceLayout h.plan t (origin f) (fileBudget f) (fileScope reg w f name) f.decls with
      | .error err => .error err
      | .ok tr =>
        let path := route tr.selected.val.2
        match run : compileWith (fileBudget f) w h path.1 with
        | .error err => .error err
        | .ok ⟨v, code⟩ =>
          (inspect tr (nameRules reg f tr.selected.val.2) path.2 code h).bind fun ok =>
            match checked : fill (fileBudget f) (path.2.sites code) with
            | .error err => .error err
            | .ok qs =>
              .ok ⟨v, name, named, fresh, ready, tr, plan, path.1, path.2, code, run, ok.down,
                qs.val, qs.property, checked⟩
    else reject (origin f) "duplicate module name"

/-- The input index is the original queue. Each node witnesses the
common scheduler's actual choice, registration and forwarded hooks. -/
inductive Chain (t : Surface.Target) :
    (reg : Registry) → (w : World) → Hooks w.rules w.types → List Surface.File → Registry → World → Type 1
  | nil (reg w h) : Chain t reg w h [] reg w
  | next {reg w h fs mid out v} (p : Pick reg fs) (picked : pick reg fs = some p)
      (file : CheckedFile t reg w h p.file mid)
      (rest : Chain t file.register mid (h.forward file.code.extension) p.rest out v) :
      Chain t reg w h fs out v

def Chain.extension {reg w h fs out v} : Chain t reg w h fs out v → Extension w v
  | .nil .. => .id _
  | .next _ _ a rest => a.code.extension.comp rest.extension

def Chain.order {reg w h fs out v} : Chain t reg w h fs out v → List Surface.File
  | .nil .. => []
  | .next p _ _ rest => p.file :: rest.order

/-- Read positions from the ordinary code alone, before filling any family. -/
def Chain.sites {reg w h fs out v} : Chain t reg w h fs out v → List (Site v)
  | .nil .. => []
  | .next _ _ a rest => (a.path.sites a.code).map (Site.map rest.extension) ++ rest.sites

def Chain.jobs {reg w h fs out v} : Chain t reg w h fs out v → List Job
  | .nil .. => []
  | .next _ _ a rest => a.jobs ++ rest.jobs

def Chain.goals {reg w h fs out v} : Chain t reg w h fs out v → List (Goal v)
  | .nil .. => []
  | .next _ _ a rest => a.goals.map (Goal.map rest.extension) ++ rest.goals

def run (t : Surface.Target) (reg : Registry) (w : World) (hooks : Hooks w.rules w.types) :
    Nat → (fs : List Surface.File) → Check (Σ out v, Chain t reg w hooks fs out v)
  | _, [] => .ok ⟨reg, w, .nil ..⟩
  | 0, f :: _ => reject (origin f) "file budget exhausted"
  | n+1, f :: fs =>
    match picked : pick reg (f :: fs) with
    | none => reject (origin f) "cyclic dependencies"
    | some p => do
      let ⟨v, a⟩ ← check t reg w hooks p.file p.ready
      let ⟨out, z, rest⟩ ← run t a.register v (hooks.forward a.code.extension) n p.rest
      return ⟨out, z, .next p picked a rest⟩

attribute [local irreducible] Standard.Prepared.rules

structure Linked (t : Surface.Target) (ss : Sources) where
  parsed : Parsed ss
  prepared : Standard.Prepared t
  preparation : ∃ full reals profile, Standard.prepare t parsed.val full reals profile = .ok prepared
  valid : prepared.rules.validTypes = true
  exports : Registry
  world : World
  files : Chain t [] (World.start prepared.rules prepared.types) prepared.hooks parsed.val exports world
  separated : exports.unavailable.all (fun (k, _) => world.vacant k) = true

variable {ss : Sources}

def link (p : Parsed ss) (t : Surface.Target)
    (full : Option ((D : Core.TypeModel) → Standard.Predicates D) := none)
    (reals : Option (Standard.RealModel t) := none) (profile : Standard.Profile t := {}) :
    Check (Linked t ss) :=
  match prep : Standard.prepare t p.val full reals profile with
  | .error err => .error err
  | .ok plan =>
    if valid : plan.rules.validTypes then (validateInputs p.val).bind fun _ => do
      let ⟨reg, w, files⟩ ← run t [] (World.start plan.rules plan.types) plan.hooks p.val.length p.val
      if ok : reg.unavailable.all (fun (k, _) => w.vacant k) then
        return ⟨p, plan, ⟨full, reals, profile, prep⟩, valid, reg, w, files, ok⟩
      else reject default "unavailable signature has a runtime implementation"
    else reject default "conflicting or malformed built-in type namespace"

def Linked.lookup (b : Linked t ss) (key : Key) := b.files.goals.find? (·.key == key)

end Silmaril.Logic.Lem.Shallow.Sized.History

namespace Silmaril.Logic.Lem.Shallow

scoped macro "lem_standard% " p:term:max t:term:max " including_sizes" : term =>
  `((success (Sized.History.link $p $t) (by as_aux_lemma => lem_rfl)).val)

scoped macro "lem_standard% " p:term:max t:term:max " with " full:term:max " including_sizes" : term =>
  `((success (Sized.History.link $p $t (some $full)) (by as_aux_lemma => lem_rfl)).val)

end Silmaril.Logic.Lem.Shallow
