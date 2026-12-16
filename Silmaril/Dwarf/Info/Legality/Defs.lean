module

public import Silmaril.Dwarf.Info.Legality.Targets

/-! # Opt-in reference checks over complete DWARF unit traversals -/

@[expose] public section
namespace Silmaril.Dwarf.Info.Legality

/-- One complete, relocated logical section and its Abbrev bytes. -/
structure Input where
  objectId : Nat
  space : Space
  endian : Wire.Endian
  sections : Sections

def Input.domain (s : Input) : Nat × Space := (s.objectId, s.space)

def Input.Complete (s : Input) (p : Profile) (idx : Traversal.Index) : Prop :=
  Traversal.Complete p s.endian s.sections s.objectId s.space idx

/-- All and only the units of these byte inputs in order. -/
inductive Traversed (p : Profile) : List Input → List DebugUnit → Prop where
  | nil : Traversed p [] []
  | cons {s : Input} {idx rest us} : s.Complete p idx → Traversed p rest us →
      Traversed p (s :: rest) (idx.units ++ us)

/-- Exact non-null entry start in a complete interpretation of one of the inputs. -/
def AtEntry (p : Profile) (inputs : List Input) (t : Target) : Prop :=
  ∃ s ∈ inputs, ∃ idx, s.Complete p idx ∧ t.owner ∈ idx.units ∧
    idx.atStart t.die.pos = some (.event t.owner.header.id (.entry t.die))

structure Certified (p : Profile) (inputs : List Input) (sup : List Supplement)
    (cat : Catalog) : Prop where
  distinct : (inputs.map Input.domain).Nodup
  descriptors : cat.supplements = sup
  bytes : Traversed p inputs cat.units
  legal : Legal cat

def readUnits (p : Profile) : List Input → Except Error (List DebugUnit)
  | [] => .ok []
  | s :: rest => do
    let idx ← Traversal.decode p s.endian s.sections s.objectId s.space
    return idx.units ++ (← readUnits p rest)

/-- Check the supplied sections together, including forward references.
Object IDs, relocations and supplementary descriptors are caller evidence. -/
def decode (p : Profile) (inputs : List Input) (sup : List Supplement := []) :
    Except Error Catalog := do
  unless (inputs.map Input.domain).Nodup do throw (.ambiguous "section domain")
  let cat := Catalog.mk (← readUnits p inputs) sup
  check cat
  return cat

end Silmaril.Dwarf.Info.Legality
