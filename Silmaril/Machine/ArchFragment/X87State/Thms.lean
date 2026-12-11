module

public import Silmaril.Machine.ArchFragment.X87State.Defs

/-! # Physical register update laws -/

public section

namespace Silmaril.Machine.ArchFragment.X87State.Bank

open Silmaril.Numeric.Ieee754 (X87Extended80)

variable (r : Bank) (p q : Fin 8) (v w : X87Extended80)

@[simp] theorem read_write : (r.write p v).read p = v :=
  RegisterFile.write_same r.read p v

@[simp] theorem read_other (h : q ≠ p) : (r.write p v).read q = r.read q :=
  RegisterFile.write_other r.read p q v h

@[simp] theorem write_current : r.write p (r.read p) = r :=
  congrArg Bank.mk (RegisterFile.write_current r.read p)

@[simp] theorem write_shadow : (r.write p v).write p w = r.write p w :=
  congrArg Bank.mk (RegisterFile.write_shadow r.read p v w)

theorem write_commute (h : p ≠ q) : (r.write p v).write q w = (r.write q w).write p v :=
  congrArg Bank.mk (RegisterFile.write_commute r.read p q v w h)

end Silmaril.Machine.ArchFragment.X87State.Bank
