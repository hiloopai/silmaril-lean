module

import Silmaril.Semantics.SQLite.Limits.Thms
import Silmaril.Semantics.SQLite.Limits.Adapter.Compile.Thms
import Silmaril.Semantics.SQLite.Limits.Adapter.HostParam.Defs
import Silmaril.Semantics.SQLite.Limits.Config.Thms

/-!
# Build checks for the SQLite Limits module

Imports all definition and theorem files to verify they compile
together without sorry or new axioms.
-/

section LimitProfileChecks

open Silmaril.SQLite.Limits

-- Default profile exists
#check LimitProfile.default

-- WithinLimits is decidable
#check (inferInstance : Decidable (WithinLimits FragmentMetrics.empty {}))

-- Empty fragment is always within limits
example : WithinLimits FragmentMetrics.empty LimitProfile.default :=
  WithinLimits.empty _

-- Relaxation is reflexive
example (p : LimitProfile) : p.Relaxes p := LimitProfile.Relaxes.refl p

-- Monotonicity: withinLimits + relaxation ⇒ withinLimits
example (m : FragmentMetrics) (s w : LimitProfile)
    (h : WithinLimits m s) (r : w.Relaxes s) : WithinLimits m w :=
  h.mono r

-- Executable checker agrees with propositional version
example (m : FragmentMetrics) (p : LimitProfile) :
    withinLimits m p = true ↔ WithinLimits m p :=
  withinLimits_iff m p

end LimitProfileChecks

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

section HostParamAdapterChecks

open Silmaril.SQLite.Limits
open Silmaril.SQLite.Limits.Adapter.HostParam

-- Max slot 1 (point-read) is within default limits
example : WithinLimits (fromMaxSlot 1) LimitProfile.default :=
  fromMaxSlot_within (by decide)

-- Max slot at the default variable-number limit
example : WithinLimits (fromMaxSlot 32766) LimitProfile.default :=
  fromMaxSlot_within (by decide)

-- Max slot above the default variable-number limit is rejected
example : ¬ WithinLimits (fromMaxSlot 32767) LimitProfile.default :=
  fromMaxSlot_exceeds (by decide)

-- No params always within limits
example (p : LimitProfile) : WithinLimits noParams p :=
  noParams_within p

-- Monotonicity: slot 5 within limits if slot 10 is
example (p : LimitProfile) (h : WithinLimits (fromMaxSlot 10) p) :
    WithinLimits (fromMaxSlot 5) p :=
  fromMaxSlot_mono (by omega) h

-- Unbound invocation always within limits
example {Ref : Type} (s : Silmaril.SQLite.Relational.Statement Ref) (p : LimitProfile) :
    WithinLimits (measureInvocation ⟨s, none⟩) p :=
  unbound_within p

-- Point-read invocation (?1) within default limits
example {Ref : Type} (s : Silmaril.SQLite.Relational.Statement Ref) (k : Int64) :
    WithinLimits (measureInvocation ⟨s, some (1, k)⟩) LimitProfile.default :=
  pointRead_within (by decide)

-- Executable checker agrees
example (n : Nat) (p : LimitProfile) :
    maxSlotWithinLimits n p = true ↔ WithinLimits (fromMaxSlot n) p :=
  maxSlotWithinLimits_iff n p

end HostParamAdapterChecks

section ConfigChecks

open Silmaril.SQLite.Limits

-- LE instance exists and is decidable
#check (inferInstance : LE LimitProfile)
#check (inferInstance : Decidable (LimitProfile.default ≤ LimitProfile.default))

-- Reflexivity
example (p : LimitProfile) : p ≤ p := LimitProfile.le_refl p

-- Default is source-admissible
example : LimitProfile.default.SourceAdmissible .sqlite3461 :=
  LimitProfile.default_sourceAdmissible

-- BoundedConfig.default exists
#check BoundedConfig.default

-- Meet and join preserve source-admissibility
example (a b : BoundedConfig .sqlite3461) : BoundedConfig .sqlite3461 :=
  a.meet b
example (a b : BoundedConfig .sqlite3461) : BoundedConfig .sqlite3461 :=
  a.join b

-- Meet/join lattice properties
example (a b : LimitProfile) : min a b ≤ a := LimitProfile.meet_le_left a b
example (a b : LimitProfile) : min a b ≤ b := LimitProfile.meet_le_right a b
example (a b : LimitProfile) : a ≤ max a b := LimitProfile.le_max_left a b
example (a b : LimitProfile) : b ≤ max a b := LimitProfile.le_max_right a b

-- Zero-policy classification
example : LimitId.exprDepth.zeroPolicy = .zeroDisables := rfl
example : LimitId.column.zeroPolicy = .zeroIsLiteral := rfl

-- Effective bound: 0-disabled → none
example : effectiveBound .zeroDisables 0 = none := rfl
example : effectiveBound .zeroDisables 1000 = some 1000 := rfl
example : effectiveBound .zeroIsLiteral 0 = some 0 := rfl

-- Column bound 32767 admissible, 32768 not
example : ({ column := 32767 } : LimitProfile).SourceAdmissible .sqlite3461 := by decide
example : ¬ ({ column := 32768 } : LimitProfile).SourceAdmissible .sqlite3461 := by
  intro h; obtain ⟨_, h2, _⟩ := h; simp [SourceBounds.sqlite3461] at h2

-- EffectiveWithinLimits: empty fragment always passes
example (p : LimitProfile) : EffectiveWithinLimits FragmentMetrics.empty p :=
  EffectiveWithinLimits.empty p

-- Raw → Effective
example (m : FragmentMetrics) (p : LimitProfile)
    (h : WithinLimits m p) : EffectiveWithinLimits m p :=
  h.toEffective

-- Default profile: effective ↔ raw
example (m : FragmentMetrics) :
    EffectiveWithinLimits m .default ↔ WithinLimits m .default :=
  effectiveWithinLimits_iff_default m

-- Effective mono under Relaxes when bounds are positive
example (m : FragmentMetrics) (s w : LimitProfile)
    (h : EffectiveWithinLimits m s)
    (rel : w.Relaxes s)
    (he : 0 < s.exprDepth)
    (hc : 0 < s.compoundSelect) :
    EffectiveWithinLimits m w :=
  h.mono_of_relaxes_pos rel he hc

-- c33eb46a: variableNumber is zeroIsLiteral, so raw adapter suffices
-- for effective semantics too (host-param effective = raw)
example : LimitId.variableNumber.zeroPolicy = .zeroIsLiteral := rfl

end ConfigChecks
