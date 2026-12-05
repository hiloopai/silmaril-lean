module

public import Silmaril.Cerberus.Bmc.ScalarRfSmt.Defs

@[expose] public section

namespace Silmaril.Cerberus.Bmc.ScalarRfScript

open CoreVariadic CoreCopySmt ScalarRfSmt Preexec
open Silmaril.Logic.Smt

/-- Keep every value name outside the `w…` selector/clock space. The suffix
is the existing canonical witness name at this value slot. -/
def valueName (k : Nat) : String := String.ofList ('v' :: (WitnessSmt.name k).toList)

def valueSort (n k : Nat) : Ty := if k < n + n then .bool else .int

def valueDecls (n : Nat) : List (String × Ty) :=
  List.ofFn fun k : Fin (n + n + n + n) => (valueName k.val, valueSort n k.val)

def declarations (n : Nat) : List (String × Ty) := WitnessSmt.declarations n ++ valueDecls n

def Sorted (n : Nat) (ρ : Model) : Prop :=
  (declarations n).all (fun d => (ρ d.1).hasSort d.2) = true

/-- Two presence slots then two signed integer slots. Activity comes from
the same fixed Preexec as the witness checks, not an extra choice. -/
def inputs {n : Nat} (active : Fin n → Bool) : Inputs n :=
  ⟨fun i => .bool (active i), fun i => .var (valueName i.val), fun i => .var (valueName (n + i.val)),
    fun i => .var (valueName (n + n + i.val)), fun i => .var (valueName (n + n + n + i.val))⟩

/-- The default case is for ill-sorted assignments; a satisfying script has
already checked every slot's sort. A false presence bit discards its integer. -/
def readCell (presence payload : Val) : Option Int :=
  match presence, payload with
  | .bool true, .int z => some z
  | _, _ => none

def decodeValues (n : Nat) (ρ : Model) : ScalarValues n :=
  ⟨fun i => readCell (ρ (valueName i.val)) (ρ (valueName (n + n + i.val))),
    fun i => readCell (ρ (valueName (n + i.val))) (ρ (valueName (n + n + n + i.val)))⟩

def encodeSlot {n : Nat} (values : ScalarValues n) (k : Nat) : Val :=
  if h₁ : k < n then .bool (values.readResult ⟨k, h₁⟩).isSome
  else if h₂ : k < n+n then .bool (values.storePayload ⟨k-n, by omega⟩).isSome
  else if h₃ : k < n+n+n then .int ((values.readResult ⟨k-(n+n), by omega⟩).getD 0)
  else if h₄ : k < n+n+n+n then .int ((values.storePayload ⟨k-(n+n+n), by omega⟩).getD 0)
  else .int 0

def encode {n : Nat} (w : WitnessSmt.Choices n) (values : ScalarValues n) : Model := fun s =>
  if s.toList.head? == some 'v' then
    encodeSlot values (WitnessSmt.nameIndex (String.ofList s.toList.tail))
  else WitnessSmt.encode w s

/-- A single script with all declarations before the assertion blocks.
The fixed witness block is unchanged except for its specified-scalar gate. -/
def script {σ : Type} {m : CoreActionMetadata.Generated σ} {raw : Edges}
    (table : CopyTable m raw) (sites : Sites (ids m.preexec).length) (x : WitnessSmt.Fixed (ids m.preexec).length) :
    Script :=
  CatSmt.script (declarations (ids m.preexec).length)
    (WitnessSmt.assertions (gateFixed sites x) ++
      (rfAssertions sites x (inputs x.active) ++ CoreCopySmt.assertions table (inputs x.active)))

end Silmaril.Cerberus.Bmc.ScalarRfScript
