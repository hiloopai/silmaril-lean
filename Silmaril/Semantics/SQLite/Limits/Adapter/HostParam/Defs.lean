module

public import Silmaril.Semantics.SQLite.Limits.Thms
public import Silmaril.Semantics.SQLite.Relational.Statement.Defs

/-!
# Limit Adapter for Host Parameter Allocation

Maps the **max resolved host-parameter slot index** to `FragmentMetrics`
and checks it against `SQLITE_LIMIT_VARIABLE_NUMBER` in a `LimitProfile`.

## Design

The host parameter worker (c33eb46a) owns parameter allocation. It
produces `n : Nat`, the maximum resolved SQLite slot index including
gaps from explicit `?NNN` numbering. This adapter consumes that `n`
directly:

* It does **not** count placeholder occurrences.
* It does **not** count distinct parameter names or strings.
* It records `maxHostParamIndex := some n` and leaves all other
  metrics as `none`.

## SQLite semantics

SQLite assigns host-parameter indices during parsing
(`sqlite3ExprAssignVarNumber` in `src/expr.c`):

* `?` — sequential, starting at 1 past the previous highest index.
* `?NNN` — explicit index NNN (1-based). Creates gaps if NNN > current max + 1.
* `:name`, `$name`, `@name` — first occurrence gets next sequential index;
  subsequent occurrences reuse the same index.

The limit `SQLITE_LIMIT_VARIABLE_NUMBER` is an inclusive upper bound on
the maximum assigned index, **not** the count of distinct parameters.
A single `?999` in a query assigns index 999 regardless of whether
indices 1–998 are used.

## Current model: point-read Invocation

The existing `Invocation.binding` carries `Option (Int32 × Int64)`:
the bind index is at most 1 in the point-read profile. This adapter
provides `measureInvocation` for existing code and the general
`fromMaxSlot` for the future worker output.

## Reference

* SQLite 3.46.1 `src/expr.c` `sqlite3ExprAssignVarNumber`
* `SQLITE_LIMIT_VARIABLE_NUMBER` = category 9
* Default 32766 (`SQLITE_MAX_VARIABLE_NUMBER` in `src/sqliteLimit.h`)
-/

@[expose] public section

namespace Silmaril.SQLite.Limits.Adapter.HostParam

open Silmaril.SQLite.Relational (Invocation)

/-- Produce `FragmentMetrics` from the max resolved host-parameter slot
    index. All other metrics are `none` — host parameter allocation
    concerns only the variable-number limit.

    * `n = 0` means no host parameters; produces `maxHostParamIndex := some 0`.
    * For the point-read profile, `n = 1` (the single `?1` slot).
    * For general queries, `n` is the highest assigned index after
      `sqlite3ExprAssignVarNumber`, including gaps from explicit `?NNN`. -/
def fromMaxSlot (n : Nat) : FragmentMetrics where
  maxHostParamIndex := some n

/-- A fragment with no host parameters has `maxHostParamIndex := none`. -/
def noParams : FragmentMetrics where
  maxHostParamIndex := none

/-- Measure a point-read `Invocation`:
    * `binding = none` → no host parameters, `maxHostParamIndex := none`
    * `binding = some (index, _)` → `maxHostParamIndex := some index.toNat`

    Note: `Int32.toNatClampNeg` clamps negative indices to 0.
    The point-read profile only uses index 1, and `BindError.range`
    rejects all other indices. The limit check is against the resolved
    index value, not the raw Int32 — this matches SQLite's internal
    representation where negative indices are invalid. -/
def measureInvocation {Ref : Type} (inv : Invocation Ref) : FragmentMetrics :=
  match inv.binding with
  | none => {}
  | some (index, _) => { maxHostParamIndex := some index.toNatClampNeg }

/-- `fromMaxSlot n` is within a profile iff `n ≤ variableNumber`. -/
theorem fromMaxSlot_within {n : Nat} {p : LimitProfile}
    (h : n ≤ p.variableNumber) :
    WithinLimits (fromMaxSlot n) p := by
  unfold fromMaxSlot WithinLimits checkMetric
  simp only [decide_eq_true_eq, and_true, true_and]
  exact h

/-- `fromMaxSlot n` violates the limit iff `n > variableNumber`. -/
theorem fromMaxSlot_exceeds {n : Nat} {p : LimitProfile}
    (h : p.variableNumber < n) :
    ¬ WithinLimits (fromMaxSlot n) p := by
  intro hw
  unfold fromMaxSlot WithinLimits checkMetric at hw
  simp only [decide_eq_true_eq, and_true, true_and] at hw
  omega

/-- No host parameters are always within any profile. -/
theorem noParams_within (p : LimitProfile) :
    WithinLimits noParams p := by
  unfold noParams WithinLimits checkMetric
  simp

/-- An unbound invocation (no host parameters) is within any profile. -/
theorem unbound_within {Ref : Type} {stmt : Silmaril.SQLite.Relational.Statement Ref}
    (p : LimitProfile) :
    WithinLimits (measureInvocation ⟨stmt, none⟩) p := by
  unfold measureInvocation WithinLimits checkMetric
  simp

/-- The point-read invocation (`?1`) is within any profile whose
    variable-number limit is at least 1. -/
theorem pointRead_within {Ref : Type} {stmt : Silmaril.SQLite.Relational.Statement Ref}
    {key : Int64} {p : LimitProfile}
    (h : 1 ≤ p.variableNumber) :
    WithinLimits (measureInvocation ⟨stmt, some (1, key)⟩) p := by
  unfold measureInvocation WithinLimits checkMetric
  simp only [decide_eq_true_eq, and_true, true_and]
  exact h

/-- Executable checker for max-slot against a profile. -/
def maxSlotWithinLimits (n : Nat) (p : LimitProfile) : Bool :=
  withinLimits (fromMaxSlot n) p

/-- Reflection: `maxSlotWithinLimits` agrees with `WithinLimits`. -/
theorem maxSlotWithinLimits_iff (n : Nat) (p : LimitProfile) :
    maxSlotWithinLimits n p = true ↔ WithinLimits (fromMaxSlot n) p :=
  withinLimits_iff (fromMaxSlot n) p

/-- `fromMaxSlot` is monotone in the slot index: if `a ≤ b` and
    `fromMaxSlot b` is within limits, then `fromMaxSlot a` is too. -/
theorem fromMaxSlot_mono {a b : Nat} {p : LimitProfile}
    (hab : a ≤ b) (hb : WithinLimits (fromMaxSlot b) p) :
    WithinLimits (fromMaxSlot a) p := by
  have hbn := fromMaxSlot_within (n := b) (p := p)
  unfold fromMaxSlot WithinLimits checkMetric at hb ⊢
  simp only [decide_eq_true_eq, and_true, true_and] at hb ⊢
  exact Nat.le_trans hab hb

/-- Merging a host-parameter metric with another fragment preserves
    the host-parameter bound when both are within limits. This follows
    from `WithinLimits.merge` but is stated for documentation. -/
theorem merge_within {m : FragmentMetrics} {n : Nat} {p : LimitProfile}
    (hm : WithinLimits m p) (hn : WithinLimits (fromMaxSlot n) p) :
    WithinLimits (m.merge (fromMaxSlot n)) p :=
  WithinLimits.merge hm hn

end Silmaril.SQLite.Limits.Adapter.HostParam
