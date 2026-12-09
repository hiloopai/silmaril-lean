module

public import Silmaril.X86.MemoryModel.Lattice.Institution.Defs
import Silmaril.X86.MemoryModel.Lattice.Thms
import Mathlib.Tactic.FinCases

public section

namespace Silmaril.Proofs.X86.MemoryModel.Lattice.Institution

open Silmaril.X86.MemoryModel.Lattice

theorem admits_mono : Monotone Checker.admits := by
  intro a b h
  fin_cases a <;> fin_cases b <;>
    first
    | exact le_rfl
    | exact fun _ hx => sc_le_tso _ hx
    | exact fun _ hx => tso_le_xl _ hx
    | exact fun _ hx => sc_le_xl _ hx
    | exact False.elim (by revert h; decide)

end Silmaril.Proofs.X86.MemoryModel.Lattice.Institution
