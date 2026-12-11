module

public import Silmaril.Formats.Sqlite.Vacuum.Clustered.Defs

/-! An explicit, pure 512 → 1024 resize of a singleton clustered image.
The caller supplies the effective request and immutable post-PRAGMA source. -/
@[expose] public section
namespace Silmaril.Formats.Sqlite.Vacuum.Resize

open BTree.Wire.Tree (Limits)
open Clustered (Verified Profile Failure)
variable {source output : Bytes} {limits : Limits}

/-- No reserve override, key rewrite or inferred page-size request. -/
structure Request (before : Verified source limits) (opt : Options) (into? : Option String) : Prop where
  inPlace : into? = none
  old : Profile before .off 2 .validated 512
  explicitSize : opt.pageSize? = some 1024
  noReserve : opt.reserve? = none
  geometry : opt.geometry before.db.image.header = .ok (1024, 0)

/-- Geometry shared by in-place and detached resize. This carries no
assumption about which file receives the output. -/
def Geometry (before : Verified source limits) (opt : Options) : Prop :=
  Profile before .off 2 .validated 512 ∧ opt.pageSize? = some 1024 ∧
    opt.reserve? = none ∧ opt.geometry before.db.image.header = .ok (1024, 0)

def checkGeometry (before : Verified source limits) (opt : Options) :
    Except Failure (PLift (Geometry before opt)) := do
  match hg : opt.geometry before.db.image.header with
  | .error e => throw (.header e)
  | .ok geometry =>
    if h : Profile before .off 2 .validated 512 ∧ opt.pageSize? = some 1024 ∧
        opt.reserve? = none ∧ geometry = (1024, 0) then
      return ⟨⟨h.1, h.2.1, h.2.2.1, h.2.2.2 ▸ hg⟩⟩
    else throw .profile

def checkRequest (before : Verified source limits) (opt : Options) (into? : Option String) :
    Except Failure (PLift (Request before opt into?)) := do
  if hi : into? = none then
    let ⟨h⟩ ← checkGeometry before opt
    return ⟨⟨hi, h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩
  else throw .into

structure Replay (before : Verified source limits) (output : Bytes) (opt : Options)
    (into? : Option String) where
  request : Request before opt into?
  after : Verified output limits
  fresh : Profile after .incremental 3 .validated 1024
  transition : InPlace.TransitionAt before.db after.db 1024
  names : after.binding.names = before.binding.names
  records : after.binding.tree.assembly.entries = before.binding.tree.assembly.entries
  declared : after.rows = before.rows

def replay (before : Verified source limits) (output : Bytes) (opt : Options) (into? : Option String) :
    Except Failure (Replay before output opt into?) := do
  let ⟨req⟩ ← checkRequest before opt into?
  let after ← Clustered.verify output limits
  if ht : Profile after .incremental 3 .validated 1024 then
    if h : InPlace.TransitionAt before.db after.db 1024 ∧ after.binding.names = before.binding.names ∧
        after.binding.tree.assembly.entries = before.binding.tree.assembly.entries ∧
        after.rows = before.rows then
      return ⟨req, after, ht, h.1, h.2.1, h.2.2.1, h.2.2.2⟩
    else throw .transition
  else throw .profile

end Silmaril.Formats.Sqlite.Vacuum.Resize
