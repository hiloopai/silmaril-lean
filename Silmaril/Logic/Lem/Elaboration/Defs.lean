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

def elaborateFile (t : Surface.Target) (reg : Registry) (w : World) (f : Surface.File)
    (ready : Ready reg f) : Check (Σ v, TypedFile t reg w f v) :=
  match named : moduleName f with
  | none => reject (origin f) "invalid Lem module filename"
  | some name =>
    match fresh : reg.lookup name with
    | some _ => reject (origin f) s!"duplicate file module {repr name}"
    | none =>
      let fuel := 4 * f.source.utf8ByteSize + 1
      (layout t (origin f) fuel (startScope reg f name) f.decls).bind fun ⟨(s, jobs), h⟩ => do
        let ⟨v, code⟩ ← compile fuel w jobs
        return ⟨v, name, named, fresh, ready, s, jobs, h, code⟩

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

def build (t : Surface.Target) (reg : Registry) (w : World) :
    Nat → (fs : List Surface.File) → Check (Build t reg w fs)
  | _, [] => .ok ⟨[], .refl [], reg, w, .nil reg w⟩
  | 0, f :: _ => reject (origin f) "file budget exhausted"
  | fuel+1, f :: fs => do
    let some p := pick reg (f :: fs)
      | reject (origin f) s!"cyclic dependencies among {repr ((f :: fs).map (·.filename))}"
    let ⟨v, typed⟩ ← elaborateFile t reg w p.file p.ready
    let rest ← build t typed.register v fuel p.rest
    return ⟨p.file :: rest.order, p.perm.trans (rest.perm.cons p.file),
      rest.exports, rest.world, .cons typed rest.files⟩

def validateInputs (fs : List Surface.File) : Check Unit := do
  let mut names := []
  for f in fs do
    let some name := moduleName f | reject (origin f) "invalid Lem module filename"
    if names.contains name then reject (origin f) s!"duplicate file module {repr name}"
    names := name :: names
  for f in fs do
    for p in f.imports do
      unless names.contains (dependency p) do
        reject p.root.span s!"missing dependency {repr (dependency p)}"

/-- Select one semantic backend. A successful build contains all supplied
files, ordered so that each direct source dependency precedes its user. -/
def linkFiles (target : Surface.Target) (inputs : List Surface.File) :
    Check (Development target inputs) :=
  if target matches .hol | .isabelle | .ocaml | .coq then
    (validateInputs inputs).bind fun _ => build target [] .initial inputs.length inputs
  else reject default "expected a HOL, Isabelle, OCaml or Coq target"

/-- Check a closed instance against the public module interfaces. The
returned term can be interpreted with `Core.Term.value` in `b.world.model`. -/
def Development.exported {t inputs} (b : Development t inputs) (p : Surface.Path)
    (a : Core.Ty 0) :
    Check (Checked b.world (publicNames b.exports) [] [] Fin.elim0 (.ident p) a) := do
  let r ← identifier b.world (publicNames b.exports) [] [] Fin.elim0 p (some a)
  requireType (ps := []) p.root.span a r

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

end Silmaril.Logic.Lem.Elaboration
