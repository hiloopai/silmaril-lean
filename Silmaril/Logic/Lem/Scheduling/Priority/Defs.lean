module

public import Silmaril.Logic.Lem.Elaboration.File.Defs

/-! # Dependency priority in a supplied batch of Lem sources -/

@[expose] public section
namespace Silmaril.Logic.Lem.Elaboration
open Surface (File)

/-- One ready file and the remaining queue, preserving all inputs. -/
structure Pick (reg : Registry) (fs : List Surface.File) where
  file : Surface.File
  rest : List Surface.File
  ready : Ready reg file
  perm : fs.Perm (file :: rest)

/-- First-ready policy. Skips blocked files without promoting prerequisites. -/
def pickReady (reg : Registry) : (fs : List Surface.File) → Option (Pick reg fs)
  | [] => none
  | f :: fs =>
    if h : Ready reg f then some ⟨f, fs, h, .refl _⟩
    else do
      let p ← pickReady reg fs
      return ⟨p.file, f :: p.rest, p.ready, (p.perm.cons f).trans (.swap ..)⟩

namespace Scheduling

/-- Remove a prerequisite by module name, retaining the order of all others. -/
inductive Located (x : String) : List File → File → List File → Prop where
  | here {f fs} : moduleName f = some x → Located x (f :: fs) f fs
  | skip {g fs f rest} : moduleName g ≠ some x → Located x fs f rest →
      Located x (g :: fs) f (g :: rest)

theorem Located.perm {x fs f rest} (h : Located x fs f rest) : fs.Perm (f :: rest) := by
  induction h with
  | here => exact .refl _
  | skip _ _ ih => exact (ih.cons _).trans (.swap ..)

def locate (x : String) : (fs : List File) → Option {p : File × List File // Located x fs p.1 p.2}
  | [] => none
  | f :: fs =>
    if h : moduleName f = some x then some ⟨(f, fs), .here h⟩
    else do
      let p ← locate x fs
      return ⟨(p.val.1, f :: p.val.2), .skip h p.property⟩

/-- The reference set orders pairs of module names and source locations.
Ties between locations of one name select the same file. -/
def missing (reg : Registry) (f : File) : Option String :=
  ((dependencies f).filter (fun x => (reg.lookup x).isNone)).min?

/-- Bring the least missing prerequisite before the blocked head.
After processing it, resume the blocked head before its siblings. -/
def pull (reg : Registry) : Nat → (fs : List File) → Option (Pick reg fs)
  | 0, _ | _, [] => none
  | n+1, f :: fs =>
    if h : Ready reg f then some ⟨f, fs, h, .refl _⟩
    else do
      let x ← missing reg f
      let q ← locate x fs
      let p ← pull reg n (q.val.1 :: f :: q.val.2)
      return ⟨p.file, p.rest, p.ready, (q.property.perm.cons f).trans ((List.Perm.swap ..).trans p.perm)⟩

end Scheduling

/-- Resolve a blocked file's dependencies before proceeding down the
input list. Acyclic paths visit at most one node per supplied file. -/
def pick (reg : Registry) (fs : List File) : Option (Pick reg fs) :=
  Scheduling.pull reg fs.length fs

end Silmaril.Logic.Lem.Elaboration
