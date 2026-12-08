module

public import Silmaril.Semantics.SQLite.Limits.Defs

/-!
# SQLite Limit Configuration: Lattice, Bounds and Effective Semantics

Formalizes the lattice structure on `LimitProfile`: componentwise order,
meet (min), join (max), compile-time admissibility from documented `#if`
checks in `src/sqliteLimit.h`, and effective semantics for 0-disabled fields.

## Raw vs effective

The **raw lattice** is the componentwise Nat order: `a ≤ b` iff
`a.field ≤ b.field` for every field. Meet is pointwise min, join is
pointwise max.

The **effective semantics** accounts for fields where 0 means "limit
disabled" (no enforcement). For these fields, 0 is effectively ∞ (top),
so raw `a ≤ b` does NOT imply effective permissiveness ordering. The
`ZeroPolicy` type classifies each field, and `effectiveBound` normalizes
raw values to `Option Nat` where `none` = no limit.

**Do not claim `WithinLimits` monotonicity in the raw `≤` when
0-disabled fields are involved.** Use `EffectiveRelaxes` instead (see
`Config/Thms.lean`).

## Compile-time admissibility

`SourceBounds` captures the documented `#if` constraints from
`src/sqliteLimit.h` for SQLite 3.46.1. Not all fields have documented
upper bounds; those without are left unconstrained rather than assigned
an invented maximum.

**Cross-field constraint**: `SQLITE_MAX_SQL_LENGTH ≤ SQLITE_MAX_LENGTH`
is enforced by `#if` / `#undef` / `#define` in `src/sqliteLimit.h`.

## Reference

* SQLite 3.46.1 limits: <https://www.sqlite.org/limits.html>
* `src/sqliteLimit.h`: compile-time defaults and `#if` bounds
* `src/main.c`: `aHardLimit[]`, `sqlite3_limit()` clipping behavior
* `src/expr.c` `exprCheckHeight`: `mxHeight>0` check (expr depth 0-disabled)
* `src/select.c`: compound select `>0` check (0-disabled)
* `src/vdbe.c`: VDBE op `>0` check (0-disabled)
* `src/vdbeaux.c`: trigger depth `>0` check (0-disabled)
-/

@[expose] public section

namespace Silmaril.SQLite.Limits

-- ============================================================
-- § 1  Componentwise Order (via Relaxes)
-- ============================================================

/-- Componentwise `≤` on `LimitProfile`: `a ≤ b` iff `b.Relaxes a`,
    i.e. every field of `a` is at most the corresponding field of `b`.

    This is the **raw** structural order. It does NOT capture effective
    permissiveness for 0-disabled fields. -/
instance : LE LimitProfile where
  le a b := b.Relaxes a

instance (a b : LimitProfile) : Decidable (b.Relaxes a) :=
  if h1 : a.length ≤ b.length then
  if h2 : a.sqlLength ≤ b.sqlLength then
  if h3 : a.column ≤ b.column then
  if h4 : a.exprDepth ≤ b.exprDepth then
  if h5 : a.compoundSelect ≤ b.compoundSelect then
  if h6 : a.vdbeOp ≤ b.vdbeOp then
  if h7 : a.functionArg ≤ b.functionArg then
  if h8 : a.attached ≤ b.attached then
  if h9 : a.likePatternLength ≤ b.likePatternLength then
  if h10 : a.variableNumber ≤ b.variableNumber then
  if h11 : a.triggerDepth ≤ b.triggerDepth then
  if h12 : a.workerThreads ≤ b.workerThreads then
  if h13 : a.hard.joinTableCap ≤ b.hard.joinTableCap then
    .isTrue ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
  else .isFalse (fun r => h13 r.joinTableCap)
  else .isFalse (fun r => h12 r.workerThreads)
  else .isFalse (fun r => h11 r.triggerDepth)
  else .isFalse (fun r => h10 r.variableNumber)
  else .isFalse (fun r => h9 r.likePatternLength)
  else .isFalse (fun r => h8 r.attached)
  else .isFalse (fun r => h7 r.functionArg)
  else .isFalse (fun r => h6 r.vdbeOp)
  else .isFalse (fun r => h5 r.compoundSelect)
  else .isFalse (fun r => h4 r.exprDepth)
  else .isFalse (fun r => h3 r.column)
  else .isFalse (fun r => h2 r.sqlLength)
  else .isFalse (fun r => h1 r.length)

instance (a b : LimitProfile) : Decidable (a ≤ b) :=
  inferInstanceAs (Decidable (b.Relaxes a))

theorem LimitProfile.le_refl (p : LimitProfile) : p ≤ p :=
  LimitProfile.Relaxes.refl p

theorem LimitProfile.le_trans {a b c : LimitProfile}
    (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c :=
  LimitProfile.Relaxes.trans hbc hab

theorem LimitProfile.le_antisymm {a b : LimitProfile}
    (hab : a ≤ b) (hba : b ≤ a) : a = b := by
  have e1 := Nat.le_antisymm hab.length hba.length
  have e2 := Nat.le_antisymm hab.sqlLength hba.sqlLength
  have e3 := Nat.le_antisymm hab.column hba.column
  have e4 := Nat.le_antisymm hab.exprDepth hba.exprDepth
  have e5 := Nat.le_antisymm hab.compoundSelect hba.compoundSelect
  have e6 := Nat.le_antisymm hab.vdbeOp hba.vdbeOp
  have e7 := Nat.le_antisymm hab.functionArg hba.functionArg
  have e8 := Nat.le_antisymm hab.attached hba.attached
  have e9 := Nat.le_antisymm hab.likePatternLength hba.likePatternLength
  have e10 := Nat.le_antisymm hab.variableNumber hba.variableNumber
  have e11 := Nat.le_antisymm hab.triggerDepth hba.triggerDepth
  have e12 := Nat.le_antisymm hab.workerThreads hba.workerThreads
  have e13 := Nat.le_antisymm hab.joinTableCap hba.joinTableCap
  rcases a with ⟨_, _, _, _, _, _, _, _, _, _, _, _, ⟨_⟩⟩
  rcases b with ⟨_, _, _, _, _, _, _, _, _, _, _, _, ⟨_⟩⟩
  simp_all

-- ============================================================
-- § 2  Meet (Min) and Join (Max)
-- ============================================================

/-- Componentwise min (meet) of two limit profiles. -/
def LimitProfile.meet (a b : LimitProfile) : LimitProfile where
  length := min a.length b.length
  sqlLength := min a.sqlLength b.sqlLength
  column := min a.column b.column
  exprDepth := min a.exprDepth b.exprDepth
  compoundSelect := min a.compoundSelect b.compoundSelect
  vdbeOp := min a.vdbeOp b.vdbeOp
  functionArg := min a.functionArg b.functionArg
  attached := min a.attached b.attached
  likePatternLength := min a.likePatternLength b.likePatternLength
  variableNumber := min a.variableNumber b.variableNumber
  triggerDepth := min a.triggerDepth b.triggerDepth
  workerThreads := min a.workerThreads b.workerThreads
  hard := { joinTableCap := min a.hard.joinTableCap b.hard.joinTableCap }

/-- Componentwise max (join) of two limit profiles. -/
def LimitProfile.join (a b : LimitProfile) : LimitProfile where
  length := max a.length b.length
  sqlLength := max a.sqlLength b.sqlLength
  column := max a.column b.column
  exprDepth := max a.exprDepth b.exprDepth
  compoundSelect := max a.compoundSelect b.compoundSelect
  vdbeOp := max a.vdbeOp b.vdbeOp
  functionArg := max a.functionArg b.functionArg
  attached := max a.attached b.attached
  likePatternLength := max a.likePatternLength b.likePatternLength
  variableNumber := max a.variableNumber b.variableNumber
  triggerDepth := max a.triggerDepth b.triggerDepth
  workerThreads := max a.workerThreads b.workerThreads
  hard := { joinTableCap := max a.hard.joinTableCap b.hard.joinTableCap }

instance : Min LimitProfile where min := LimitProfile.meet
instance : Max LimitProfile where max := LimitProfile.join

theorem LimitProfile.meet_le_left (a b : LimitProfile) : min a b ≤ a :=
  show a.Relaxes (a.meet b) from ⟨
    Nat.min_le_left .., Nat.min_le_left .., Nat.min_le_left ..,
    Nat.min_le_left .., Nat.min_le_left .., Nat.min_le_left ..,
    Nat.min_le_left .., Nat.min_le_left .., Nat.min_le_left ..,
    Nat.min_le_left .., Nat.min_le_left .., Nat.min_le_left ..,
    Nat.min_le_left ..⟩

theorem LimitProfile.meet_le_right (a b : LimitProfile) : min a b ≤ b :=
  show b.Relaxes (a.meet b) from ⟨
    Nat.min_le_right .., Nat.min_le_right .., Nat.min_le_right ..,
    Nat.min_le_right .., Nat.min_le_right .., Nat.min_le_right ..,
    Nat.min_le_right .., Nat.min_le_right .., Nat.min_le_right ..,
    Nat.min_le_right .., Nat.min_le_right .., Nat.min_le_right ..,
    Nat.min_le_right ..⟩

theorem LimitProfile.le_meet {c a b : LimitProfile}
    (hca : c ≤ a) (hcb : c ≤ b) : c ≤ min a b := by
  show (a.meet b).Relaxes c
  exact ⟨Nat.le_min_of_le_of_le hca.length hcb.length,
         Nat.le_min_of_le_of_le hca.sqlLength hcb.sqlLength,
         Nat.le_min_of_le_of_le hca.column hcb.column,
         Nat.le_min_of_le_of_le hca.exprDepth hcb.exprDepth,
         Nat.le_min_of_le_of_le hca.compoundSelect hcb.compoundSelect,
         Nat.le_min_of_le_of_le hca.vdbeOp hcb.vdbeOp,
         Nat.le_min_of_le_of_le hca.functionArg hcb.functionArg,
         Nat.le_min_of_le_of_le hca.attached hcb.attached,
         Nat.le_min_of_le_of_le hca.likePatternLength hcb.likePatternLength,
         Nat.le_min_of_le_of_le hca.variableNumber hcb.variableNumber,
         Nat.le_min_of_le_of_le hca.triggerDepth hcb.triggerDepth,
         Nat.le_min_of_le_of_le hca.workerThreads hcb.workerThreads,
         Nat.le_min_of_le_of_le hca.joinTableCap hcb.joinTableCap⟩

theorem LimitProfile.le_max_left (a b : LimitProfile) : a ≤ max a b := by
  show (a.join b).Relaxes a
  exact ⟨Nat.le_max_left .., Nat.le_max_left .., Nat.le_max_left ..,
         Nat.le_max_left .., Nat.le_max_left .., Nat.le_max_left ..,
         Nat.le_max_left .., Nat.le_max_left .., Nat.le_max_left ..,
         Nat.le_max_left .., Nat.le_max_left .., Nat.le_max_left ..,
         Nat.le_max_left ..⟩

theorem LimitProfile.le_max_right (a b : LimitProfile) : b ≤ max a b := by
  show (a.join b).Relaxes b
  exact ⟨Nat.le_max_right .., Nat.le_max_right .., Nat.le_max_right ..,
         Nat.le_max_right .., Nat.le_max_right .., Nat.le_max_right ..,
         Nat.le_max_right .., Nat.le_max_right .., Nat.le_max_right ..,
         Nat.le_max_right .., Nat.le_max_right .., Nat.le_max_right ..,
         Nat.le_max_right ..⟩

theorem LimitProfile.max_le {a b c : LimitProfile}
    (hac : a ≤ c) (hbc : b ≤ c) : max a b ≤ c := by
  show c.Relaxes (a.join b)
  exact ⟨Nat.max_le_of_le_of_le hac.length hbc.length,
         Nat.max_le_of_le_of_le hac.sqlLength hbc.sqlLength,
         Nat.max_le_of_le_of_le hac.column hbc.column,
         Nat.max_le_of_le_of_le hac.exprDepth hbc.exprDepth,
         Nat.max_le_of_le_of_le hac.compoundSelect hbc.compoundSelect,
         Nat.max_le_of_le_of_le hac.vdbeOp hbc.vdbeOp,
         Nat.max_le_of_le_of_le hac.functionArg hbc.functionArg,
         Nat.max_le_of_le_of_le hac.attached hbc.attached,
         Nat.max_le_of_le_of_le hac.likePatternLength hbc.likePatternLength,
         Nat.max_le_of_le_of_le hac.variableNumber hbc.variableNumber,
         Nat.max_le_of_le_of_le hac.triggerDepth hbc.triggerDepth,
         Nat.max_le_of_le_of_le hac.workerThreads hbc.workerThreads,
         Nat.max_le_of_le_of_le hac.joinTableCap hbc.joinTableCap⟩

-- ============================================================
-- § 3  Zero-Disabled Semantics
-- ============================================================

/-- Policy for how a raw limit value of 0 is interpreted at runtime.

    SQLite enforces some limits only when their value is `> 0`;
    setting such a limit to 0 **disables** enforcement entirely.
    This breaks raw-lattice monotonicity: 0 is rawly minimal but
    effectively maximal (most permissive).

    Ref: SQLite 3.46.1 source; each `zeroDisables` citation is the
    `>0` guard in the enforcing function. -/
inductive ZeroPolicy where
  /-- 0 means no limit is enforced (the check is skipped).
      * `exprDepth`: `src/expr.c exprCheckHeight` — `mxHeight>0`
      * `compoundSelect`: `src/select.c` — `aLimit[…]>0`
      * `vdbeOp`: `src/vdbe.c` — `aLimit[…]>0`
      * `triggerDepth`: `src/vdbeaux.c` — `aLimit[…]>0` -/
  | zeroDisables
  /-- 0 means the literal bound is 0 (highly restrictive or the natural
      default, as with `workerThreads = 0` = no worker threads). -/
  | zeroIsLiteral
  deriving DecidableEq, Repr

/-- The zero-policy for each `sqlite3_limit()` category. -/
def LimitId.zeroPolicy : LimitId → ZeroPolicy
  | .exprDepth      => .zeroDisables
  | .compoundSelect => .zeroDisables
  | .vdbeOp         => .zeroDisables
  | .triggerDepth   => .zeroDisables
  | _               => .zeroIsLiteral

/-- Compute the effective bound from a raw limit value.
    * `zeroDisables` with 0 → `none` (no limit enforced)
    * otherwise → `some raw` -/
def effectiveBound : ZeroPolicy → Nat → Option Nat
  | .zeroDisables, 0 => none
  | _, n => some n

/-- Check a metric value against an effective bound.
    * `none` bound → always passes (no limit enforced)
    * `none` metric → always passes (metric not applicable)
    * `some n, some b` → `n ≤ b` -/
def checkEffective : Option Nat → Option Nat → Bool
  | _, none => true
  | none, _ => true
  | some n, some b => n ≤ b

-- ============================================================
-- § 4  Source-Documented Compile-Time Bounds
-- ============================================================

/-- Documented compile-time constraints from `#if` checks in
    `src/sqliteLimit.h` for a specific SQLite version.

    Only bounds with explicit `#if` / `#error` checks are recorded.
    Fields without documented hard caps (exprDepth, compoundSelect,
    vdbeOp, likePatternLength, triggerDepth, workerThreads) are
    unconstrained here — their practical bound is C `int` representation,
    which we do not model.

    Ref: SQLite 3.46.1 `src/sqliteLimit.h`. -/
structure SourceBounds where
  /-- `#if SQLITE_MAX_LENGTH<100` (line ~12). -/
  lengthMin : Nat := 100
  /-- `#if SQLITE_MAX_COLUMN>32767` (line ~79). Column index stored as
      `i16` in `src/sqliteInt.h`, hard upper bound `SHRT_MAX`. -/
  columnMax : Nat := 32767
  /-- `#if SQLITE_MAX_FUNCTION_ARG>127` (line ~109). Index stored as
      `u8` in function-arg arrays, hard upper bound 127. -/
  functionArgMax : Nat := 127
  /-- `#if SQLITE_MAX_ATTACHED<0 || SQLITE_MAX_ATTACHED>125` (line ~127).
      Bits reserved in `dbOptFlags`, hard upper bound 125. -/
  attachedMax : Nat := 125
  /-- `#if SQLITE_MAX_VARIABLE_NUMBER<1` (line ~135). -/
  variableNumberMin : Nat := 1
  deriving DecidableEq, Repr

/-- Standard bounds for SQLite 3.46.1 with default compile settings. -/
def SourceBounds.sqlite3461 : SourceBounds := {}

/-- A limit profile satisfies source-documented constraints.

    Checks the five documented `#if` bounds plus the cross-field
    constraint `sqlLength ≤ length` (from `#if SQLITE_MAX_SQL_LENGTH >
    SQLITE_MAX_LENGTH` → `#undef`/`#define` in `src/sqliteLimit.h`).

    Unconstrained fields are not checked. -/
def LimitProfile.SourceAdmissible (p : LimitProfile) (sb : SourceBounds) : Prop :=
  sb.lengthMin ≤ p.length ∧
  p.column ≤ sb.columnMax ∧
  p.functionArg ≤ sb.functionArgMax ∧
  p.attached ≤ sb.attachedMax ∧
  sb.variableNumberMin ≤ p.variableNumber ∧
  p.sqlLength ≤ p.length    -- cross-field: SQL_LENGTH ≤ LENGTH

instance (p : LimitProfile) (sb : SourceBounds) :
    Decidable (p.SourceAdmissible sb) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

/-- The default profile is source-admissible for SQLite 3.46.1. -/
theorem LimitProfile.default_sourceAdmissible :
    LimitProfile.default.SourceAdmissible .sqlite3461 := by
  decide

-- ============================================================
-- § 5  Bounded Configuration Subtype
-- ============================================================

/-- A limit profile that satisfies source-documented constraints.
    Parameterized by `SourceBounds` for version specificity. -/
structure BoundedConfig (sb : SourceBounds) where
  /-- The underlying limit profile. -/
  config : LimitProfile
  /-- Proof that the profile satisfies source constraints. -/
  admissible : config.SourceAdmissible sb

/-- The default profile as a bounded config. -/
def BoundedConfig.default : BoundedConfig .sqlite3461 :=
  ⟨.default, LimitProfile.default_sourceAdmissible⟩

-- ============================================================
-- § 6  Closure of BoundedConfig under Meet/Join
-- ============================================================

/-- Source-admissibility is preserved by meet (componentwise min).

    Proof sketch per constraint type:
    * Upper bounds: `min(a.f, b.f) ≤ a.f ≤ max`, by transitivity.
    * Lower bounds: `min ≤ a.f` and `min ≤ b.f`, so `min ≤ min(a.f, b.f)`.
    * Cross-field (`sqlLength ≤ length`): `a.sql ≤ a.len` and
      `b.sql ≤ b.len` imply `min(a.sql, b.sql) ≤ min(a.len, b.len)`. -/
theorem SourceAdmissible_meet {sb : SourceBounds} {a b : LimitProfile}
    (ha : a.SourceAdmissible sb) (hb : b.SourceAdmissible sb) :
    (min a b).SourceAdmissible sb := by
  obtain ⟨ha1, ha2, ha3, ha4, ha5, ha6⟩ := ha
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6⟩ := hb
  show (LimitProfile.meet a b).SourceAdmissible sb
  exact ⟨Nat.le_min_of_le_of_le ha1 hb1,
         Nat.le_trans (Nat.min_le_left ..) ha2,
         Nat.le_trans (Nat.min_le_left ..) ha3,
         Nat.le_trans (Nat.min_le_left ..) ha4,
         Nat.le_min_of_le_of_le ha5 hb5,
         Nat.le_min_of_le_of_le
           (Nat.le_trans (Nat.min_le_left ..) ha6)
           (Nat.le_trans (Nat.min_le_right ..) hb6)⟩

/-- Source-admissibility is preserved by join (componentwise max). -/
theorem SourceAdmissible_join {sb : SourceBounds} {a b : LimitProfile}
    (ha : a.SourceAdmissible sb) (hb : b.SourceAdmissible sb) :
    (max a b).SourceAdmissible sb := by
  obtain ⟨ha1, ha2, ha3, ha4, ha5, ha6⟩ := ha
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6⟩ := hb
  show (LimitProfile.join a b).SourceAdmissible sb
  exact ⟨Nat.le_trans ha1 (Nat.le_max_left ..),
         Nat.max_le_of_le_of_le ha2 hb2,
         Nat.max_le_of_le_of_le ha3 hb3,
         Nat.max_le_of_le_of_le ha4 hb4,
         Nat.le_trans ha5 (Nat.le_max_left ..),
         Nat.max_le_of_le_of_le
           (Nat.le_trans ha6 (Nat.le_max_left ..))
           (Nat.le_trans hb6 (Nat.le_max_right ..))⟩

/-- Meet of two bounded configs. -/
def BoundedConfig.meet {sb : SourceBounds}
    (a b : BoundedConfig sb) : BoundedConfig sb :=
  ⟨min a.config b.config, SourceAdmissible_meet a.admissible b.admissible⟩

/-- Join of two bounded configs. -/
def BoundedConfig.join {sb : SourceBounds}
    (a b : BoundedConfig sb) : BoundedConfig sb :=
  ⟨max a.config b.config, SourceAdmissible_join a.admissible b.admissible⟩

/-- Note: `SourceAdmissible` is **not** downward-closed under `≤`.
    A profile `a ≤ b` can violate lower bounds (`lengthMin ≤ length`,
    `variableNumberMin ≤ variableNumber`) or the cross-field constraint
    (`sqlLength ≤ length`) even when `b` satisfies them. It **is**
    closed under meet and join (see above). -/
private def _sourceAdmissible_not_downward_closed_docs := ()

-- ============================================================
-- § 7  Boundary Examples
-- ============================================================

section BoundaryExamples

/-- Column bound 32767 is source-admissible (at the `#if` cap). -/
example : ({ column := 32767 } : LimitProfile).SourceAdmissible .sqlite3461 := by
  decide

/-- Column bound 32768 is NOT source-admissible (exceeds the `#if` cap). -/
example : ¬ ({ column := 32768 } : LimitProfile).SourceAdmissible .sqlite3461 := by
  intro h; obtain ⟨_, h2, _⟩ := h
  simp [SourceBounds.sqlite3461] at h2

/-- Function-arg bound 127 is admissible (at the `#if` cap). -/
example : ({ functionArg := 127 } : LimitProfile).SourceAdmissible .sqlite3461 := by
  decide

/-- Function-arg bound 128 is NOT admissible. -/
example : ¬ ({ functionArg := 128 } : LimitProfile).SourceAdmissible .sqlite3461 := by
  intro h; obtain ⟨_, _, h3, _⟩ := h
  simp [SourceBounds.sqlite3461] at h3

/-- Attached bound 125 is admissible (at the `#if` cap). -/
example : ({ attached := 125 } : LimitProfile).SourceAdmissible .sqlite3461 := by
  decide

/-- Attached bound 126 is NOT admissible. -/
example : ¬ ({ attached := 126 } : LimitProfile).SourceAdmissible .sqlite3461 := by
  intro h; obtain ⟨_, _, _, h4, _⟩ := h
  simp [SourceBounds.sqlite3461] at h4

/-- Cross-field constraint: sqlLength > length is rejected. -/
example : ¬ ({ length := 500, sqlLength := 600 } : LimitProfile).SourceAdmissible .sqlite3461 := by
  intro h; obtain ⟨_, _, _, _, _, h6⟩ := h
  simp at h6

/-- Effective bound: exprDepth 0 → no limit. -/
example : effectiveBound .zeroDisables 0 = none := rfl

/-- Effective bound: exprDepth 1000 → limit 1000. -/
example : effectiveBound .zeroDisables 1000 = some 1000 := rfl

/-- Effective bound: column 0 → literal 0 (restrictive). -/
example : effectiveBound .zeroIsLiteral 0 = some 0 := rfl

/-- Effective check: disabled bound accepts anything. -/
example : checkEffective (some 999999) none = true := rfl

/-- Meet is commutative (a consequence of Nat.min commutativity). -/
example (a b : LimitProfile) : min a b ≤ min b a := by
  exact LimitProfile.le_meet (LimitProfile.meet_le_right a b)
    (LimitProfile.meet_le_left a b)

/-- LE and Relaxes correspond. -/
example (a b : LimitProfile) (h : a ≤ b) : b.Relaxes a := h
example (a b : LimitProfile) (h : b.Relaxes a) : a ≤ b := h

end BoundaryExamples

end Silmaril.SQLite.Limits
