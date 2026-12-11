module

public import Silmaril.Machine.RegisterFile
public import Silmaril.Numeric.Ieee754.X87Extended80.Storage

/-! # Physical x87 storage and the local environment -/

@[expose] public section

namespace Silmaril.Machine.ArchFragment.X87State

open Silmaril.Numeric.Ieee754 (X87Extended80)

/-- Physical R0–R7, including the contents of slots tagged empty. -/
structure Bank where
  read : RegisterFile (Fin 8) X87Extended80

def Bank.write (r : Bank) (p : Fin 8) (v : X87Extended80) : Bank :=
  ⟨RegisterFile.write r.read p v⟩

/-- The complete local environment modeled by the feature machine.
TOP belongs exclusively to the status word. -/
structure State extends Bank where
  status : BitVec 16
  control : BitVec 16
  tag : BitVec 16

end Silmaril.Machine.ArchFragment.X87State
