module

import Silmaril.Machine.SQLite.Limits.Adapter.Compile.Thms

section CompileAdapterChecks

open Silmaril.SQLite.Limits
open Silmaril.SQLite.Limits.Adapter.Compile
open Silmaril.Machine.SQLite.VirtualMachine.Writable.Compile

-- Stmt is Measurable
#check (inferInstance : Measurable Stmt)

-- A simple scan is within default limits (join ≤ 64, width ≤ 2000)
example : WithinLimits (measureStmt (Stmt.scan ⟨⟨0⟩, ⟨0⟩⟩ 5)) LimitProfile.default :=
  scan_within (by decide) (by decide)

-- A simple insert is within default limits
example : WithinLimits (measureStmt (Stmt.insert ⟨⟨0⟩, ⟨0⟩⟩ [.null, .null])) LimitProfile.default :=
  insert_within (by decide) (by decide)

-- A scan with width 2001 exceeds the default column limit
example : ¬ WithinLimits (measureStmt (Stmt.scan ⟨⟨0⟩, ⟨0⟩⟩ 2001)) LimitProfile.default := by
  intro h
  have := h.2.2.2.2.2.1
  simp [checkMetric, measureStmt, LimitProfile.default] at this

-- A profile with column limit 3000 accepts width 2001
example : WithinLimits (measureStmt (Stmt.scan ⟨⟨0⟩, ⟨0⟩⟩ 2001))
    { (LimitProfile.default) with column := 3000 } :=
  scan_within (by decide) (by decide)

-- Script check: empty script is within any profile
example (p : LimitProfile) : WithinLimits (measureScript []) p :=
  WithinLimits.empty p

end CompileAdapterChecks
