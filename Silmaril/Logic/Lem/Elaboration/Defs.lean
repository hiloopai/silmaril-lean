module

public import Silmaril.Logic.Lem.Elaboration.File.Defs
public import Silmaril.Logic.Lem.Elaboration.Code.Check
public import Silmaril.Logic.Lem.Elaboration.Layout.Check
public import Silmaril.Logic.Lem.Surface.Defs

/-! # Link a closed set of Lem sources, without filesystem or ambient imports -/

@[expose] public section
namespace Silmaril.Logic.Lem.Elaboration

def origin (f : Surface.File) : Surface.Span :=
  let p := {file := f.filename : Surface.Position}
  ⟨p, p⟩

def elaborateFileWith (t : Surface.Target) (reg : Registry) (w : World)
    (hooks : Hooks w.rules w.types) (f : Surface.File)
    (ready : Ready reg f) : Check (Σ v, TypedFile t reg w f v) :=
  match named : moduleName f with
  | none => reject (origin f) "invalid Lem module filename"
  | some name =>
    match fresh : reg.lookup name with
    | some _ => reject (origin f) s!"duplicate file module {repr name}"
    | none =>
      let fuel := 4 * f.source.utf8ByteSize + 1
      let start := fileScope reg w f name
      (layoutWith hooks.plan t (origin f) fuel start f.decls).bind fun ⟨(s, jobs), h⟩ => do
        let ⟨v, code⟩ ← compileWith fuel w hooks jobs
        return ⟨v, name, named, fresh, ready, s, jobs, h, code⟩

def elaborateFile (t : Surface.Target) (reg : Registry) (w : World) :=
  elaborateFileWith t reg w {}

/-- Take the first ready file, keeping the relative order of those left. -/
structure Pick (reg : Registry) (fs : List Surface.File) where
  file : Surface.File
  rest : List Surface.File
  ready : Ready reg file
  perm : fs.Perm (file :: rest)

def pick (reg : Registry) : (fs : List Surface.File) → Option (Pick reg fs)
  | [] => none
  | f :: fs =>
    if h : Ready reg f then some ⟨f, fs, h, .refl _⟩
    else do
      let p ← pick reg fs
      return ⟨p.file, f :: p.rest, p.ready, (p.perm.cons f).trans (.swap ..)⟩

def buildChain (t : Surface.Target) (reg : Registry) (w : World)
    (hooks : Hooks w.rules w.types) :
    Nat → (fs : List Surface.File) → Check (Build t reg w fs)
  | _, [] => .ok ⟨[], .refl [], reg, w, .nil reg w⟩
  | 0, f :: _ => reject (origin f) "file budget exhausted"
  | fuel+1, f :: fs => do
    let some p := pick reg (f :: fs)
      | reject (origin f) s!"cyclic dependencies among {repr ((f :: fs).map (·.filename))}"
    let ⟨v, typed⟩ ← elaborateFileWith t reg w hooks p.file p.ready
    let rest ← buildChain t typed.register v (hooks.forward typed.code.extension) fuel p.rest
    return ⟨p.file :: rest.order, p.perm.trans (rest.perm.cons p.file),
      rest.exports, rest.world, .cons typed rest.files⟩

/-- Both runtime lookup channels are monotone along extensions. Checking
the completed registry also excludes collisions in every prefix. -/
def buildWith (t : Surface.Target) (reg : Registry) (w : World)
    (hooks : Hooks w.rules w.types) (fuel : Nat) (fs : List Surface.File) :
    Check (Build t reg w fs) := do
  let b ← buildChain t reg w hooks fuel fs
  if b.separated then return b
  let clash := b.exports.unavailable.find? fun (k, _) => !b.world.vacant k
  reject default s!"unavailable signature has a runtime implementation: {repr (clash.map Prod.fst)}"

def build (t : Surface.Target) (reg : Registry) (w : World) := buildWith t reg w {}

def validateAgainst (reg : Registry) (fs : List Surface.File) : Check Unit := do
  let mut names := reg.map Prod.fst
  for f in fs do
    let some name := moduleName f | reject (origin f) "invalid Lem module filename"
    if names.contains name then reject (origin f) s!"duplicate file module {repr name}"
    names := name :: names
  for f in fs do
    for p in f.imports do
      unless names.contains (dependency p) do
        reject p.root.span s!"missing dependency {repr (dependency p)}"

def validateInputs := validateAgainst []

/-- Select one semantic backend. A successful build contains all supplied
files, ordered so that each direct source dependency precedes its user. -/
def linkFiles (target : Surface.Target) (inputs : List Surface.File) :
    Check (Development target inputs) :=
  if target matches .hol | .isabelle | .ocaml | .coq then
    (validateInputs inputs).bind fun _ => build target [] .initial inputs.length inputs
  else reject default "expected a HOL, Isabelle, OCaml or Coq target"

/-- Continue from certified interfaces. Old files are retained exactly,
without re-running any of their adapters. -/
def linkAfter {r D prev} (hooks : Hooks (some r) D)
    (imports : DevelopmentWith r D prev) (inputs : List Surface.File) :
    Check (DevelopmentWith r D (prev ++ inputs)) :=
  if !r.validTypes then reject default "conflicting or malformed built-in type namespace"
  else
  if r.target matches .hol | .isabelle | .ocaml | .coq | .lem then
    (validateAgainst imports.exports inputs).bind fun _ => do
      let next ← buildWith r.target imports.exports imports.world
        (Hooks.forward (w := World.start r D) hooks imports.files.extension) inputs.length inputs
      return imports.append next
  else reject default "expected a HOL, Isabelle, OCaml, Coq or Lem transformation target"

def linkFilesWith (r : Rules) (D : Core.TypeModel) (hooks : Hooks (some r) D)
    (inputs : List Surface.File) : Check (DevelopmentWith r D inputs) :=
  linkAfter hooks (prev := []) ⟨[], .refl [], [], World.start r D, .nil _ _⟩ inputs

/-- Recover the original public family specification in its defining
namespace, even after imports, renaming or local shadowing. -/
def Build.familySpec {t inputs reg w} (b : Build t reg w inputs) (k : Key) :
    Option (Namespace × Surface.Scheme) :=
  b.files.jobs.findSome? fun
    | .install s ⟨_, .spec _ _ ty⟩ p => do
      let (x, _, _) ← p.pendingFamily
      guard (s.key x == k)
      return (s.visible, ty)
    | _ => none

/-- Check a closed instance against the public module interfaces. The
returned term can be interpreted with `Core.Term.value` in `b.world.model`. -/
def Build.exported {t inputs reg w} (b : Build t reg w inputs) (p : Surface.Path)
    (a : Core.Ty 0) :
    Check (Checked b.world (publicNames b.exports) [] [] Fin.elim0 (.ident p) a) := do
  let r ← identifier b.world (publicNames b.exports) [] [] Fin.elim0 p (some a)
  requireType (ps := []) p.root.span a r

abbrev Development.exported {t inputs} (b : Development t inputs) := Build.exported b

abbrev Sources := List (String × String)

def parseSources (sources : Sources) : Check (List Surface.File) :=
  sources.mapM fun (filename, text) => Surface.parseFileNamed filename text

structure SourceDevelopment (target : Surface.Target) (sources : Sources) where
  inputs : List Surface.File
  parsed : parseSources sources = .ok inputs
  development : Development target inputs

/-- Parse each original text and link the resulting files as one development. -/
def linkSources (target : Surface.Target) (sources : Sources) :
    Check (SourceDevelopment target sources) :=
  match h : parseSources sources with
  | .error err => .error err
  | .ok fs => do return ⟨fs, h, ← linkFiles target fs⟩

structure SourceDevelopmentWith (r : Rules) (D : Core.TypeModel) (sources : Sources) where
  inputs : List Surface.File
  parsed : parseSources sources = .ok inputs
  development : DevelopmentWith r D inputs

def linkSourcesWith (r : Rules) (D : Core.TypeModel) (hooks : Hooks (some r) D)
    (sources : Sources) : Check (SourceDevelopmentWith r D sources) :=
  match h : parseSources sources with
  | .error err => .error err
  | .ok fs => do return ⟨fs, h, ← linkFilesWith r D hooks fs⟩

end Silmaril.Logic.Lem.Elaboration
