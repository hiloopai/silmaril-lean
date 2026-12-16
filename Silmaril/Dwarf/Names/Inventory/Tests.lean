module

import Silmaril.Dwarf.Names.Inventory.Thms
meta import Silmaril.Dwarf.Names.Inventory.Defs

open Silmaril.Dwarf Silmaril.Dwarf.Names Silmaril.Dwarf.Names.Inventory

private def routine : Fact := ⟨⟨0, .info, 0⟩, 13, 0x2e, false, some [97], some [98], [0x52], []⟩
private def variableFact : Fact := { routine with tag := 0x34, attrs := [2], locationOps := [3] }

example : expected [routine] = [routine.key [97], routine.key [98]] := by decide +kernel
example : expected [{ routine with attrs := [] }] = [] := by decide +kernel
example : expected [{ routine with declaration := true }] = [] := by decide +kernel
example : expected [{ routine with name := none }] = [] := by decide +kernel
example : expected [variableFact] = [variableFact.key [97]] := by decide +kernel
example : Fact.Eligible { variableFact with locationOps := [0x10, 0x9b] } := by decide +kernel
example : ¬Fact.Eligible { variableFact with locationOps := [0x10] } := by decide +kernel
example : ¬Fact.Eligible { variableFact with attrs := [] } := by decide +kernel

private def cu : Info.DebugUnit :=
  ⟨⟨⟨0, .info, 0⟩, .v5, .dwarf32, 8, 0, .compile, 27⟩,
   ⟨12, 13, none, 1, 0x11, true, []⟩,
   [.entry ⟨13, 26, some 12, 2, 0x2e, false,
      [⟨3, 8, .octets [97]⟩, ⟨0x6e, 8, .octets [98]⟩, ⟨0x52, 1, .unsigned 42⟩]⟩, .close 26 27]⟩

private def ctx : Links.Context := { info := ⟨{ units := [cu] }, fun _ _ => none, .little⟩ }
private def one (ch : UInt8) : Index.Table :=
  ⟨.dwarf32, ⟨[0], [], []⟩, [], [], [], 128,
    [⟨[ch], 0, 0, 3, [⟨0, 2, 0x2e, .cu 0, 13, .absent, none⟩]⟩], []⟩

-- Correct links alone miss the missing alias.
#guard (Links.check ctx 0 (one 97)).isOk
#guard !(verify ctx 0 [one 97] (expected [routine])).isOk
#guard (verify ctx 0 [one 97, one 98] (expected [routine])).isOk
#guard !(verify ctx 0 [one 97, one 98] [routine.key [97]]).isOk
#guard !(verify ctx 0 [one 97, one 98] (expected [{ routine with unit := ⟨1, .info, 0⟩ }])).isOk
#guard !(verify ctx 0 [] (expected [routine])).isOk
#guard (verify ctx 0 [one 97, one 98, one 97] (expected [routine])).isOk
#guard !(verifyFacts ctx 0 [] [{ routine with tag := 0x4080 }]).isOk
