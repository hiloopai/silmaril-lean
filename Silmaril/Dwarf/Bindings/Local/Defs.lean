module

public import Silmaril.Dwarf.Bindings.Defs
public import Silmaril.Dwarf.Location.Defs

/-! # Machine validation of concrete locals -/

@[expose] public section
namespace Silmaril.Dwarf.Bindings

/-- Map resolved code coverage without changing endpoints or order. -/
def Binding.locationScope (b : Binding) : List Location.Span :=
  (b.start.extent b.owner.code).map fun s => ⟨s.lo, s.hi⟩

/-- Preserve the machine fault separately from binding and comparison failures. -/
inductive CheckError where
  | binding (reason : Problem)
  | machine (fault : Location.Fault)
  deriving DecidableEq, Repr

def hasHole : Location.Description → Bool
  | .whole .absent => true
  | .whole _ => false
  | .composite pieces => pieces.any fun p => match p.source with
    | .absent => true
    | _ => false

/-- Classify a negative comparison. Machine faults have already taken priority. -/
def comparisonProblem (ls : Location.Locations) (pc : Nat) : Problem :=
  let ds := ls.select pc
  if ds.isEmpty then .unavailable
  else if ds.any hasHole then .incomplete
  else .mismatch

/-- Check all copies of one concrete local in the same machine snapshot. -/
def validateLocal (rows : Result (List Binding)) (key : Key)
    (storage : DieId → Result Location.Locations) (m : Location.Machine) (fb : Option Nat)
    (truth : Result (Observation Location.Expected)) : Except CheckError Unit := do
  let b ← (lookup rows m.pc key).mapError CheckError.binding
  let t ← truth.mapError CheckError.binding
  if t ≠ b.observe t.value then throw (.binding .mismatch)
  let ls ← (storage b.entity.die).mapError CheckError.binding
  let agrees ← (Location.verifyAtPC b.locationScope ls m fb t.value).mapError CheckError.machine
  if agrees then return () else throw (.binding (comparisonProblem ls m.pc))

/-- Identity, active ancestry, at least one applicable description and every copy truthful. -/
def LocalCorrect (rows : Result (List Binding)) (key : Key)
    (storage : DieId → Result Location.Locations) (m : Location.Machine) (fb : Option Nat)
    (truth : Result (Observation Location.Expected)) : Prop :=
  ∃ xs b expected ls, rows = .ok xs ∧ ValidBindings xs ∧
    Unique xs (Binding.Matches m.pc key) b ∧ b.owner.Active m.pc ∧
    truth = .ok (b.observe expected) ∧ storage b.entity.die = .ok ls ∧
    Location.AtPCTrue b.locationScope ls m fb expected

end Silmaril.Dwarf.Bindings
end
