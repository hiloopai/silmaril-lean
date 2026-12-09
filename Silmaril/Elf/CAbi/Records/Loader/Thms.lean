module

public import Silmaril.Elf.CAbi.Records.Loader.Defs
import Silmaril.Proofs.Elf.CAbi.Records.Loader

/-! # Dynamic entries and the loader model

`Silmaril.Elf.Link.DynElf.Elf.dynFrom` is the `_DYNAMIC` reader behind the loader model and
`Silmaril.Elf.Parse.dynamic`. Run on a byte buffer, it reads exactly the raw records of
`Elf64_Dyn.readArray`: same entries, same stopping rule at `DT_NULL`, same failures.
-/

@[expose] public section
namespace Silmaril.Elf.CAbi.Records

open Silmaril.Elf.Link.DynElf (Rd)

theorem Elf64_Dyn.dynFrom_run (bytes : Bytes) (offset count : Nat) :
    Rd.run bytes.readLE (Silmaril.Elf.Link.DynElf.Elf.dynFrom offset count) =
      (Elf64_Dyn.readArray bytes offset count).map (List.map Elf64_Dyn.toPair) :=
  Proofs.Elf.CAbi.Records.dynFrom_run bytes offset count

/-- The same statement for the AST's `Silmaril.Elf.Dyn` entries. -/
theorem Elf64_Dyn.dynFrom_run_ast (bytes : Bytes) (offset count : Nat) :
    (Rd.run bytes.readLE (Silmaril.Elf.Link.DynElf.Elf.dynFrom offset count)).map
        (List.map fun (t, v) => (⟨t, v⟩ : Silmaril.Elf.Dyn)) =
      (Elf64_Dyn.readArray bytes offset count).map (List.map Elf64_Dyn.toAst) :=
  Proofs.Elf.CAbi.Records.dynFrom_run_ast bytes offset count

@[simp] theorem Elf64_Dyn.ofAst?_toAst (entry : Elf64_Dyn) :
    Elf64_Dyn.ofAst? entry.toAst = some entry :=
  Proofs.Elf.CAbi.Records.ofAst?_toAst entry

theorem Elf64_Dyn.toAst_of_ofAst? {entry : Silmaril.Elf.Dyn} {raw : Elf64_Dyn}
    (h : Elf64_Dyn.ofAst? entry = some raw) : raw.toAst = entry :=
  Proofs.Elf.CAbi.Records.toAst_of_ofAst? h

end Silmaril.Elf.CAbi.Records
