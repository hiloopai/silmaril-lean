module

import Silmaril.X86.MemoryModel.Lattice.Institution.Thms
import Silmaril.X86.MemoryModel.Lattice.Thms

namespace Silmaril.X86.MemoryModel.Lattice

open CategoryTheory Opposite Silmaril.Logic.Institution
open Silmaril.X86.MemoryModel.Axiomatic.Sanity (sb)

example : Fintype.card Checker = 3 := by decide
example : Checker.tso ⊓ Checker.xl = Checker.tso := by decide
example : Checker.tso ⊔ Checker.xl = Checker.xl := by decide

private def xlToTso : op Checker.xl ⟶ op Checker.tso := opHomOfLE (by decide)
private def tsoToSc : op Checker.tso ⟶ op Checker.sc := opHomOfLE (by decide)

private def sbTso : (Checker.institution.I.obj (op Checker.tso)).Mod :=
  Discrete.mk ⟨sb, sep_sc_tso.1⟩

-- XL's model reduct for the signature arrow XL → TSO accepts the TSO witness and keeps it.
example : ((Checker.institution.I.map xlToTso).mod.obj sbTso).as.val = sb := rfl

example (φ : (Checker.institution.I.obj (op Checker.xl)).Sen) :
    (Checker.institution.I.obj (op Checker.tso)).Sat sbTso
        ((Checker.institution.I.map xlToTso).sen φ) ↔
      (Checker.institution.I.obj (op Checker.xl)).Sat
        ((Checker.institution.I.map xlToTso).mod.obj sbTso) φ :=
  (Checker.institution.I.map xlToTso).sat sbTso φ

-- The reductions compose SC → TSO → XL, opposite to the signature arrows.
example : (Checker.institution.I.map (xlToTso ≫ tsoToSc)).mod =
    (Checker.institution.I.map tsoToSc).mod ⋙ (Checker.institution.I.map xlToTso).mod :=
  congrArg Corridor.mod (Checker.institution.I.map_comp xlToTso tsoToSc)

-- Reversing the reduction while still keeping the candidate would not work.
example : sb ∉ Checker.sc.admits := sep_sc_tso.2

end Silmaril.X86.MemoryModel.Lattice
