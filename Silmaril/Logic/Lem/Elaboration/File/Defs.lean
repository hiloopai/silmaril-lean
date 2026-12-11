module

public import Silmaril.Logic.Lem.NameRestriction.Inactive

/-! # Typed files and developments in dependency order -/

@[expose] public section
namespace Silmaril.Logic.Lem.Elaboration

/-- Store resolved transitive file dependencies separately from the names
that this file re-exports. -/
structure Interface where
  exports : Namespace
  requires : List String
  restrictions : NameRestriction.Table := []

abbrev Registry := List (String × Interface)

def publicNames (reg : Registry) : Namespace :=
  .mk [] [] (reg.map fun (x, m) => (x, m.exports))

/-- The compiler driver intersects full module paths with its file table.
A nested module path is not the identity of a top-level file. -/
def accessible (reg : Registry) (paths : List Key) : List String :=
  (paths.flatMap fun p => match p with
    | [x] => match reg.lookup x with
      | some m => x :: m.requires
      | none => []
    | _ => []).eraseDups

/-- Lem's ASCII capitalization of the basename. Only ordinary .lem filenames
are accepted. Directory names do not contribute to module identity. -/
def moduleName (f : Surface.File) : Option String := do
  let 'm' :: 'e' :: 'l' :: '.' :: rest := f.filename.toList.reverse | none
  let c :: cs := (rest.takeWhile (· != '/')).reverse | none
  guard (c.isAlpha && cs.all (fun x => x.isAlphanum || x == '_' || x == '\''))
  return String.ofList (c.toUpper :: cs)

def InSources (inputs : List Surface.File) (path : Key) (d : Surface.DeclNode) : Prop :=
  ∃ f ∈ inputs, ∃ name, moduleName f = some name ∧ Occurs d [name] f.decls path

def dependency (p : Surface.Path) : String :=
  match p.root.val.toList with
  | [] => ""
  | c :: cs => String.ofList (c.toUpper :: cs)

def dependencies (f : Surface.File) : List String := f.imports.map dependency

def Ready (reg : Registry) (f : Surface.File) : Prop :=
  ∀ x ∈ dependencies f, (reg.lookup x).isSome

instance (reg : Registry) (f : Surface.File) : Decidable (Ready reg f) :=
  inferInstanceAs (Decidable (∀ x ∈ dependencies f, (reg.lookup x).isSome))

/-- A topological order expressed solely on source files and names. -/
inductive Ordered : List String → List Surface.File → Prop where
  | nil {seen} : Ordered seen []
  | cons {seen name f fs} : moduleName f = some name → name ∉ seen →
      (∀ x ∈ dependencies f, x ∈ seen) → Ordered (name :: seen) fs → Ordered seen (f :: fs)

/-- Filter the registry by exact source imports and their resolved transitive
imports. Scheduling on roots alone must not make unrelated modules visible. -/
def startScope (reg : Registry) (f : Surface.File) (name : String) : Scope :=
  let names := accessible reg (f.imports.map components)
  {path := [name], visible := publicNames (reg.filter fun p => names.contains p.1)}

/-- Named built-ins are visible in every adapted file but are not exported
as declarations of that file. All module entries still come from imports. -/
def fileScope (reg : Registry) (w : World) (f : Surface.File) (name : String) : Scope :=
  let s := startScope reg f name
  let seed := (w.rules.map Rules.initialTypes).getD {}
  let symbols : Symbols := {types := seed.types.map (fun c => (c.name, c)), typeBindings := seed.typeBindings}
  {s with adapted := w.rules.isSome, builtins := seed.typeNames,
          sourceFile := some f, block := f.decls, remaining := f.decls,
          undefinedKeys := (w.rules.map fun r => Unavailable.sites r.target [name] [] f.decls).getD []
          visible := .table [] [] s.visible.modules symbols}

/-- Use only the interfaces visible to this file, including transitive imports.
Declarations contribute canonical keys, including those in nested modules. -/
def nameRules (reg : Registry) (f : Surface.File) (jobs : List Job) : NameRestriction.Table :=
  let names := accessible reg (f.imports.map components)
  (reg.filter fun p => names.contains p.1).flatMap (·.2.restrictions) ++ jobs.flatMap NameRestriction.introduced

/-- The interface and code of one checked file over its predecessors. -/
structure TypedFile (t : Surface.Target) (reg : Registry) (w : World) (f : Surface.File)
    (v : World) where
  name : String
  named : moduleName f = some name
  fresh : reg.lookup name = none
  ready : Ready reg f
  finalScope : Scope
  jobs : List Job
  layout : Layout t (fileScope reg w f name) f.decls finalScope jobs
  code : Code w jobs v
  namesChecked : nameRules reg f jobs ≠ [] → NameRestriction.CodeOK (nameRules reg f jobs) code ∧
    NameRestriction.Inspected t (nameRules reg f jobs) jobs v (fileScope reg w f name) f.decls finalScope

variable {t : Surface.Target} {reg out : Registry} {w v : World} {f : Surface.File}

theorem TypedFile.namesOK (a : TypedFile t reg w f v) (h : nameRules reg f a.jobs ≠ []) :
    NameRestriction.CodeOK (nameRules reg f a.jobs) a.code := (a.namesChecked h).1

def TypedFile.register (a : TypedFile t reg w f v) : Registry :=
  (a.name, ⟨a.finalScope.exports, accessible reg a.finalScope.requests,
    a.jobs.flatMap NameRestriction.introduced⟩) :: reg

/-- Every file sees the global identities of all predecessors. Its source
namespace is restricted separately by `startScope`. -/
inductive Files (t : Surface.Target) :
    Registry → World → List Surface.File → Registry → World → Type 1 where
  | nil (reg : Registry) (w : World) : Files t reg w [] reg w
  | cons {reg w f mid fs out v : _} (first : TypedFile t reg w f mid)
      (rest : Files t first.register mid fs out v) : Files t reg w (f :: fs) out v

def Files.extension {reg out : Registry} {w v : World} {fs : List Surface.File} :
    Files t reg w fs out v → Extension w v
  | .nil .. => .id _
  | .cons a tail => a.code.extension.comp tail.extension

def Files.obligations {reg out : Registry} {w v : World} {fs : List Surface.File} :
    Files t reg w fs out v → List (Obligation v)
  | .nil .. => []
  | .cons a tail => a.code.obligations.map (Obligation.map tail.extension) ++ tail.obligations

def Files.claims {reg out : Registry} {w v : World} {fs : List Surface.File} :
    Files t reg w fs out v → List (Claim v)
  | .nil .. => []
  | .cons a tail => a.code.claims.map (Claim.map tail.extension) ++ tail.claims

def Files.jobs {reg out : Registry} {w v : World} {fs : List Surface.File} :
    Files t reg w fs out v → List Job
  | .nil .. => []
  | .cons a tail => a.jobs ++ tail.jobs

def Files.append {a b c : Registry} {u v z : World} {xs ys : List Surface.File}
    (head : Files t a u xs b v) (tail : Files t b v ys c z) : Files t a u (xs ++ ys) c z :=
  match head with
  | .nil .. => tail
  | .cons x more => .cons x (more.append tail)

/-- No supplied input may be dropped or duplicated by scheduling. -/
structure Build (t : Surface.Target) (reg : Registry) (w : World) (inputs : List Surface.File) where
  order : List Surface.File
  perm : inputs.Perm order
  exports : Registry
  world : World
  files : Files t reg w order exports world

def Build.append {xs ys} (a : Build t reg w xs) (b : Build t a.exports a.world ys) :
    Build t reg w (xs ++ ys) :=
  ⟨a.order ++ b.order, a.perm.append b.perm, b.exports, b.world, a.files.append b.files⟩

/-- Check *all* registered files, including those inaccessible to the
current file. A private slot of a later installer must not give any of
these keys an implementation. -/
def Registry.unavailable (reg : Registry) : List (Key × Signature) :=
  reg.flatMap fun m => m.2.exports.symbols.unavailable

def World.vacant (w : World) (k : Key) : Bool :=
  (w.lookup k).isNone && (w.familyAt k).isNone

def Build.separated {fs} (b : Build t reg w fs) : Bool :=
  b.exports.unavailable.all fun (k, _) => b.world.vacant k

/-- The import environment must itself be a checked development, including
the derivation of every module interface under the same rules and target. -/
abbrev DevelopmentWith (r : Rules) (D : Core.TypeModel) (inputs : List Surface.File) :=
  Build r.target [] (World.start r D) inputs

abbrev Development (t : Surface.Target) (inputs : List Surface.File) :=
  Build t [] World.initial inputs

def Build.obligations {inputs} (b : Build t reg w inputs) : List (Obligation b.world) := b.files.obligations

def Build.obligation? {inputs} (b : Build t reg w inputs) (key : Key) : Option (Obligation b.world) :=
  b.obligations.find? (fun c => c.key == key)

def Build.claims {inputs} (b : Build t reg w inputs) : List (Claim b.world) := b.files.claims

def Build.claim? {inputs} (b : Build t reg w inputs) (key : Key) : Option (Claim b.world) :=
  b.claims.find? (fun c => c.key == key)

end Silmaril.Logic.Lem.Elaboration
