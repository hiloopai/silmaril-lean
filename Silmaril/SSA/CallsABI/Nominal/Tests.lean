module

import Silmaril.SSA.CallsABI.Nominal.Erase
import Silmaril.SSA.CallsABI.Nominal.Views.Syntax
meta import Lean.Elab.Command

/-! An LP64 caller of malloc. The signature specifies the interface.
Allocation, failure and effects belong to the supplied handler. -/

-- Keep the whole generic API usable without application or backend imports.
open Lean in
run_cmd do
  for m in (← getEnv).header.moduleNames do
    if m.toString.toLower.contains "sqlite" ||
        (`Silmaril.X86).isPrefixOf m || (`Silmaril.Machine).isPrefixOf m then
      throwError "Unexpected dependency {m}"

namespace Silmaril.SSA.CallsABI.Nominal.Tests

def malloc : Decl := ⟨.foreign "malloc", .sysv64, ⟨[.i64], some (.ptr "void")⟩⟩

def caller : Body where
  types := [.i64, .ptr "void", .ptr "node"]
  self := { malloc with target := .local "allocate" }
  calls := [malloc]

def site : Site caller := ⟨malloc, by decide +kernel⟩

example : check? caller malloc = some site :=
  (check_spec ..).2 rfl

/-- Retagging the result changes the source signature even if the machine
uses exactly the same register bits. -/
example :
    let wrong := { malloc with sig := ⟨[.i64], some (.ptr "node")⟩ }
    wrong.erase = malloc.erase ∧ (check? caller wrong).isNone := by decide +kernel

/-- Preserve the complete handler trace, including when it returns null. -/
example {W E R : Type} (m : Model W E) (size : BitVec 64)
    (k : Val (.ptr "void") → Rel W E R) :
    (site.call m (⟨size⟩, ())).bind k =
      (site.erase.call m (size, ())).bind (fun bits => k ⟨bits⟩) :=
  erase_bind site m (⟨size⟩, ()) k

end Silmaril.SSA.CallsABI.Nominal.Tests
