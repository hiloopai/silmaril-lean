module

public import Mathlib.Order.Lattice
public import Mathlib.Order.BoundedOrder.Basic
public import Silmaril.Semantics.SQLite.Limits.Defs

/-!
# SQLite Limit Configuration: Lattice, Bounds, Effective Semantics and Security

Registers `LimitProfile` with the Mathlib order hierarchy:

* `PartialOrder` — componentwise `≤` via `Relaxes`
* `Lattice` — `⊓` = pointwise `min`, `⊔` = pointwise `max`
* `DistribLattice` — each coordinate is `Nat` (a linear order)
* `OrderBot` — `⊥` = all-zeros profile (most restrictive raw bound)
* No `OrderTop` / `CompleteLattice` — `Nat` has no top

Additional modules:
* **Source-admissibility** — documented `#if` compile-time bounds
* **Zero-disabled semantics** — `effectiveBound` for 0-means-disabled fields
* **Security hardening** — partial `RuntimeOverride` from
  <https://www.sqlite.org/security.html>; materialized as
  `LimitProfile.security3461` via `securityRuntimeLimits.apply .default`
* **`BoundedConfig`** — subtype closed under `⊓`/`⊔`, with `Lattice` instance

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
`src/sqliteLimit.h` for SQLite 3.46.1 and 3.51.0. Not all fields have
documented upper bounds; those without are left unconstrained rather
than assigned an invented maximum.

**Cross-field constraint**: `SQLITE_MAX_SQL_LENGTH ≤ SQLITE_MAX_LENGTH`
is enforced by `#if` / `#undef` / `#define` in `src/sqliteLimit.h`.
This is an inequality of the form `x ≤ y` between profile fields,
which is preserved by pointwise min/max (lattice closure).

## Reference

* SQLite 3.46.1 / 3.51.0 limits: <https://www.sqlite.org/limits.html>
* SQLite security: <https://www.sqlite.org/security.html>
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

-- ============================================================
-- § 2a  Mathlib Order Hierarchy
-- ============================================================

instance : PartialOrder LimitProfile where
  le_refl := LimitProfile.le_refl
  le_trans _ _ _ := LimitProfile.le_trans
  le_antisymm _ _ := LimitProfile.le_antisymm

/-- `LimitProfile` is a distributive lattice with `⊓` = componentwise min
    and `⊔` = componentwise max. Each coordinate is `Nat` (a linear order,
    hence distributive). `min`/`max` and `⊓`/`⊔` are interchangeable. -/
instance : Lattice LimitProfile where
  sup := LimitProfile.join
  le_sup_left _ _ :=
    show (LimitProfile.join _ _).Relaxes _ from ⟨
      Nat.le_max_left .., Nat.le_max_left .., Nat.le_max_left ..,
      Nat.le_max_left .., Nat.le_max_left .., Nat.le_max_left ..,
      Nat.le_max_left .., Nat.le_max_left .., Nat.le_max_left ..,
      Nat.le_max_left .., Nat.le_max_left .., Nat.le_max_left ..,
      Nat.le_max_left ..⟩
  le_sup_right _ _ :=
    show (LimitProfile.join _ _).Relaxes _ from ⟨
      Nat.le_max_right .., Nat.le_max_right .., Nat.le_max_right ..,
      Nat.le_max_right .., Nat.le_max_right .., Nat.le_max_right ..,
      Nat.le_max_right .., Nat.le_max_right .., Nat.le_max_right ..,
      Nat.le_max_right .., Nat.le_max_right .., Nat.le_max_right ..,
      Nat.le_max_right ..⟩
  sup_le _ _ _ hac hbc :=
    show LimitProfile.Relaxes _ (LimitProfile.join _ _) from ⟨
      Nat.max_le_of_le_of_le hac.length hbc.length,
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
  inf := LimitProfile.meet
  inf_le_left _ _ :=
    show LimitProfile.Relaxes _ (LimitProfile.meet _ _) from ⟨
      Nat.min_le_left .., Nat.min_le_left .., Nat.min_le_left ..,
      Nat.min_le_left .., Nat.min_le_left .., Nat.min_le_left ..,
      Nat.min_le_left .., Nat.min_le_left .., Nat.min_le_left ..,
      Nat.min_le_left .., Nat.min_le_left .., Nat.min_le_left ..,
      Nat.min_le_left ..⟩
  inf_le_right _ _ :=
    show LimitProfile.Relaxes _ (LimitProfile.meet _ _) from ⟨
      Nat.min_le_right .., Nat.min_le_right .., Nat.min_le_right ..,
      Nat.min_le_right .., Nat.min_le_right .., Nat.min_le_right ..,
      Nat.min_le_right .., Nat.min_le_right .., Nat.min_le_right ..,
      Nat.min_le_right .., Nat.min_le_right .., Nat.min_le_right ..,
      Nat.min_le_right ..⟩
  le_inf _ _ _ hca hcb :=
    show (LimitProfile.meet _ _).Relaxes _ from ⟨
      Nat.le_min_of_le_of_le hca.length hcb.length,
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

instance : DistribLattice LimitProfile where
  le_sup_inf _ _ _ := by
    show (LimitProfile.join _ (LimitProfile.meet _ _)).Relaxes
         ((LimitProfile.join _ _).meet (LimitProfile.join _ _))
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [LimitProfile.meet, LimitProfile.join] <;> omega

/-- The all-zeros profile: every field is 0, `hard.joinTableCap = 0`.
    Bottom of the raw componentwise lattice (most restrictive). -/
def LimitProfile.zero : LimitProfile where
  length := 0; sqlLength := 0; column := 0; exprDepth := 0
  compoundSelect := 0; vdbeOp := 0; functionArg := 0; attached := 0
  likePatternLength := 0; variableNumber := 0; triggerDepth := 0
  workerThreads := 0; hard := { joinTableCap := 0 }

instance : Bot LimitProfile where bot := LimitProfile.zero

instance : OrderBot LimitProfile where
  bot_le _ := show LimitProfile.Relaxes _ LimitProfile.zero from
    ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
     Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
     Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
     Nat.zero_le _⟩

-- ============================================================
-- § 2b  Backward-Compatible Aliases
-- ============================================================

/-- Alias for `inf_le_left`. -/
theorem LimitProfile.meet_le_left (a b : LimitProfile) : a ⊓ b ≤ a := inf_le_left

/-- Alias for `inf_le_right`. -/
theorem LimitProfile.meet_le_right (a b : LimitProfile) : a ⊓ b ≤ b := inf_le_right

/-- Alias for `le_inf`. -/
theorem LimitProfile.le_meet {c a b : LimitProfile}
    (hca : c ≤ a) (hcb : c ≤ b) : c ≤ a ⊓ b := le_inf hca hcb

/-- Alias for `le_sup_left`. -/
theorem LimitProfile.le_max_left (a b : LimitProfile) : a ≤ a ⊔ b := le_sup_left

/-- Alias for `le_sup_right`. -/
theorem LimitProfile.le_max_right (a b : LimitProfile) : b ≤ a ⊔ b := le_sup_right

/-- Alias for `sup_le`. -/
theorem LimitProfile.max_le {a b c : LimitProfile}
    (hac : a ≤ c) (hbc : b ≤ c) : a ⊔ b ≤ c := sup_le hac hbc

-- ============================================================
-- § 2c  Fieldwise Simp Lemmas
-- ============================================================

@[simp] theorem LimitProfile.inf_length (a b : LimitProfile) : (a ⊓ b).length = min a.length b.length := rfl
@[simp] theorem LimitProfile.inf_sqlLength (a b : LimitProfile) : (a ⊓ b).sqlLength = min a.sqlLength b.sqlLength := rfl
@[simp] theorem LimitProfile.inf_column (a b : LimitProfile) : (a ⊓ b).column = min a.column b.column := rfl
@[simp] theorem LimitProfile.inf_exprDepth (a b : LimitProfile) : (a ⊓ b).exprDepth = min a.exprDepth b.exprDepth := rfl
@[simp] theorem LimitProfile.inf_compoundSelect (a b : LimitProfile) : (a ⊓ b).compoundSelect = min a.compoundSelect b.compoundSelect := rfl
@[simp] theorem LimitProfile.inf_vdbeOp (a b : LimitProfile) : (a ⊓ b).vdbeOp = min a.vdbeOp b.vdbeOp := rfl
@[simp] theorem LimitProfile.inf_functionArg (a b : LimitProfile) : (a ⊓ b).functionArg = min a.functionArg b.functionArg := rfl
@[simp] theorem LimitProfile.inf_attached (a b : LimitProfile) : (a ⊓ b).attached = min a.attached b.attached := rfl
@[simp] theorem LimitProfile.inf_likePatternLength (a b : LimitProfile) : (a ⊓ b).likePatternLength = min a.likePatternLength b.likePatternLength := rfl
@[simp] theorem LimitProfile.inf_variableNumber (a b : LimitProfile) : (a ⊓ b).variableNumber = min a.variableNumber b.variableNumber := rfl
@[simp] theorem LimitProfile.inf_triggerDepth (a b : LimitProfile) : (a ⊓ b).triggerDepth = min a.triggerDepth b.triggerDepth := rfl
@[simp] theorem LimitProfile.inf_workerThreads (a b : LimitProfile) : (a ⊓ b).workerThreads = min a.workerThreads b.workerThreads := rfl
@[simp] theorem LimitProfile.inf_joinTableCap (a b : LimitProfile) : (a ⊓ b).hard.joinTableCap = min a.hard.joinTableCap b.hard.joinTableCap := rfl

@[simp] theorem LimitProfile.sup_length (a b : LimitProfile) : (a ⊔ b).length = max a.length b.length := rfl
@[simp] theorem LimitProfile.sup_sqlLength (a b : LimitProfile) : (a ⊔ b).sqlLength = max a.sqlLength b.sqlLength := rfl
@[simp] theorem LimitProfile.sup_column (a b : LimitProfile) : (a ⊔ b).column = max a.column b.column := rfl
@[simp] theorem LimitProfile.sup_exprDepth (a b : LimitProfile) : (a ⊔ b).exprDepth = max a.exprDepth b.exprDepth := rfl
@[simp] theorem LimitProfile.sup_compoundSelect (a b : LimitProfile) : (a ⊔ b).compoundSelect = max a.compoundSelect b.compoundSelect := rfl
@[simp] theorem LimitProfile.sup_vdbeOp (a b : LimitProfile) : (a ⊔ b).vdbeOp = max a.vdbeOp b.vdbeOp := rfl
@[simp] theorem LimitProfile.sup_functionArg (a b : LimitProfile) : (a ⊔ b).functionArg = max a.functionArg b.functionArg := rfl
@[simp] theorem LimitProfile.sup_attached (a b : LimitProfile) : (a ⊔ b).attached = max a.attached b.attached := rfl
@[simp] theorem LimitProfile.sup_likePatternLength (a b : LimitProfile) : (a ⊔ b).likePatternLength = max a.likePatternLength b.likePatternLength := rfl
@[simp] theorem LimitProfile.sup_variableNumber (a b : LimitProfile) : (a ⊔ b).variableNumber = max a.variableNumber b.variableNumber := rfl
@[simp] theorem LimitProfile.sup_triggerDepth (a b : LimitProfile) : (a ⊔ b).triggerDepth = max a.triggerDepth b.triggerDepth := rfl
@[simp] theorem LimitProfile.sup_workerThreads (a b : LimitProfile) : (a ⊔ b).workerThreads = max a.workerThreads b.workerThreads := rfl
@[simp] theorem LimitProfile.sup_joinTableCap (a b : LimitProfile) : (a ⊔ b).hard.joinTableCap = max a.hard.joinTableCap b.hard.joinTableCap := rfl

@[simp] theorem LimitProfile.bot_length : (⊥ : LimitProfile).length = 0 := rfl
@[simp] theorem LimitProfile.bot_sqlLength : (⊥ : LimitProfile).sqlLength = 0 := rfl
@[simp] theorem LimitProfile.bot_column : (⊥ : LimitProfile).column = 0 := rfl
@[simp] theorem LimitProfile.bot_exprDepth : (⊥ : LimitProfile).exprDepth = 0 := rfl
@[simp] theorem LimitProfile.bot_compoundSelect : (⊥ : LimitProfile).compoundSelect = 0 := rfl
@[simp] theorem LimitProfile.bot_functionArg : (⊥ : LimitProfile).functionArg = 0 := rfl
@[simp] theorem LimitProfile.bot_variableNumber : (⊥ : LimitProfile).variableNumber = 0 := rfl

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
    `src/sqliteLimit.h`. Each field records a bound enforced by an
    explicit `#if` / `#error` guard. Parameterized by version: defaults
    are the common bounds shared by SQLite 3.46.1 and 3.51.0.

    **exprDepth** has no documented `#if` bound in `sqliteLimit.h`; its
    practical cap is C `int` representation, which we do not model.

    Ref: `src/sqliteLimit.h` in SQLite 3.46.1 and 3.51.0
    (`src/main.c` for `aHardLimit[]`, `sqlite3_limit()` clipping). -/
structure SourceBounds where
  /-- `#if SQLITE_MAX_LENGTH<100`. -/
  lengthMin : Nat := 100
  /-- `#if SQLITE_MAX_SQL_LENGTH<100`. -/
  sqlLengthMin : Nat := 100
  /-- `#if SQLITE_MAX_COLUMN>32767`. Column index stored as `i16`,
      hard upper bound `SHRT_MAX`. -/
  columnMax : Nat := 32767
  /-- `#if SQLITE_MAX_COMPOUND_SELECT<2`. -/
  compoundSelectMin : Nat := 2
  /-- `#if SQLITE_MAX_VDBE_OP<40`. -/
  vdbeOpMin : Nat := 40
  /-- `#if SQLITE_MAX_FUNCTION_ARG>N` where N = 127 (3.46.1, stored as
      `u8`) or 32767 (3.51.0, storage widened). -/
  functionArgMax : Nat := 127
  /-- `#if SQLITE_MAX_ATTACHED<0 || SQLITE_MAX_ATTACHED>125`. Bits
      reserved in `dbOptFlags`, hard upper bound 125. -/
  attachedMax : Nat := 125
  /-- `#if SQLITE_MAX_LIKE_PATTERN_LENGTH<1`. -/
  likePatternLengthMin : Nat := 1
  /-- `#if SQLITE_MAX_VARIABLE_NUMBER<1`. -/
  variableNumberMin : Nat := 1
  /-- `#if SQLITE_MAX_TRIGGER_DEPTH<1`. -/
  triggerDepthMin : Nat := 1
  /-- `#if SQLITE_MAX_WORKER_THREADS>50`
      (`SQLITE_MAX_WORKER_THREADS_MAX = 50`). Build-feature dependent;
      0 when compiled without `SQLITE_MAX_WORKER_THREADS`. -/
  workerThreadsMax : Nat := 50
  deriving DecidableEq, Repr

/-- Standard bounds for SQLite 3.46.1. `functionArgMax = 127`. -/
def SourceBounds.sqlite3461 : SourceBounds := {}

/-- Bounds for SQLite 3.51.0. `functionArgMax` widened to 32767. -/
def SourceBounds.sqlite3510 : SourceBounds where
  functionArgMax := 32767

/-- A limit profile satisfies source-documented constraints.

    Checks all documented `#if` bounds plus the cross-field constraint
    `sqlLength ≤ length` (from `#if SQLITE_MAX_SQL_LENGTH >
    SQLITE_MAX_LENGTH` → `#undef`/`#define` in `src/sqliteLimit.h`).

    Every conjunct is either a pointwise upper/lower bound or the
    cross-field inequality `x ≤ y` between two profile fields. Both
    forms are preserved by componentwise min/max (see `SourceAdmissible_meet`,
    `SourceAdmissible_join`). -/
def LimitProfile.SourceAdmissible (p : LimitProfile) (sb : SourceBounds) : Prop :=
  sb.lengthMin ≤ p.length ∧
  sb.sqlLengthMin ≤ p.sqlLength ∧
  p.column ≤ sb.columnMax ∧
  sb.compoundSelectMin ≤ p.compoundSelect ∧
  sb.vdbeOpMin ≤ p.vdbeOp ∧
  p.functionArg ≤ sb.functionArgMax ∧
  p.attached ≤ sb.attachedMax ∧
  sb.likePatternLengthMin ≤ p.likePatternLength ∧
  sb.variableNumberMin ≤ p.variableNumber ∧
  sb.triggerDepthMin ≤ p.triggerDepth ∧
  p.workerThreads ≤ sb.workerThreadsMax ∧
  p.sqlLength ≤ p.length    -- cross-field: SQL_LENGTH ≤ LENGTH

instance (p : LimitProfile) (sb : SourceBounds) :
    Decidable (p.SourceAdmissible sb) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

/-- The default profile is source-admissible for SQLite 3.46.1. -/
theorem LimitProfile.default_sourceAdmissible :
    LimitProfile.default.SourceAdmissible .sqlite3461 := by decide

/-- The default profile is also source-admissible for SQLite 3.51.0
    (the wider `functionArgMax = 32767` still admits `functionArg = 127`). -/
theorem LimitProfile.default_sourceAdmissible_3510 :
    LimitProfile.default.SourceAdmissible .sqlite3510 := by decide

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
  obtain ⟨ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10, ha11, ha12⟩ := ha
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12⟩ := hb
  show (LimitProfile.meet a b).SourceAdmissible sb
  exact ⟨Nat.le_min_of_le_of_le ha1 hb1,       -- lengthMin ≤ min(len)
         Nat.le_min_of_le_of_le ha2 hb2,       -- sqlLengthMin ≤ min(sqlLen)
         Nat.le_trans (Nat.min_le_left ..) ha3, -- min(col) ≤ columnMax
         Nat.le_min_of_le_of_le ha4 hb4,       -- compoundSelectMin ≤ min(cs)
         Nat.le_min_of_le_of_le ha5 hb5,       -- vdbeOpMin ≤ min(vdbe)
         Nat.le_trans (Nat.min_le_left ..) ha6, -- min(func) ≤ functionArgMax
         Nat.le_trans (Nat.min_le_left ..) ha7, -- min(att) ≤ attachedMax
         Nat.le_min_of_le_of_le ha8 hb8,       -- likePatternLengthMin ≤ min(like)
         Nat.le_min_of_le_of_le ha9 hb9,       -- variableNumberMin ≤ min(var)
         Nat.le_min_of_le_of_le ha10 hb10,     -- triggerDepthMin ≤ min(trig)
         Nat.le_trans (Nat.min_le_left ..) ha11, -- min(wt) ≤ workerThreadsMax
         Nat.le_min_of_le_of_le               -- cross-field: min(sql) ≤ min(len)
           (Nat.le_trans (Nat.min_le_left ..) ha12)
           (Nat.le_trans (Nat.min_le_right ..) hb12)⟩

/-- Source-admissibility is preserved by join (componentwise max). -/
theorem SourceAdmissible_join {sb : SourceBounds} {a b : LimitProfile}
    (ha : a.SourceAdmissible sb) (hb : b.SourceAdmissible sb) :
    (max a b).SourceAdmissible sb := by
  obtain ⟨ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10, ha11, ha12⟩ := ha
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12⟩ := hb
  show (LimitProfile.join a b).SourceAdmissible sb
  exact ⟨Nat.le_trans ha1 (Nat.le_max_left ..),   -- lengthMin ≤ max(len)
         Nat.le_trans ha2 (Nat.le_max_left ..),   -- sqlLengthMin ≤ max(sqlLen)
         Nat.max_le_of_le_of_le ha3 hb3,         -- max(col) ≤ columnMax
         Nat.le_trans ha4 (Nat.le_max_left ..),   -- compoundSelectMin ≤ max(cs)
         Nat.le_trans ha5 (Nat.le_max_left ..),   -- vdbeOpMin ≤ max(vdbe)
         Nat.max_le_of_le_of_le ha6 hb6,         -- max(func) ≤ functionArgMax
         Nat.max_le_of_le_of_le ha7 hb7,         -- max(att) ≤ attachedMax
         Nat.le_trans ha8 (Nat.le_max_left ..),   -- likePatternLengthMin ≤ max(like)
         Nat.le_trans ha9 (Nat.le_max_left ..),   -- variableNumberMin ≤ max(var)
         Nat.le_trans ha10 (Nat.le_max_left ..),  -- triggerDepthMin ≤ max(trig)
         Nat.max_le_of_le_of_le ha11 hb11,       -- max(wt) ≤ workerThreadsMax
         Nat.max_le_of_le_of_le                   -- cross-field: max(sql) ≤ max(len)
           (Nat.le_trans ha12 (Nat.le_max_left ..))
           (Nat.le_trans hb12 (Nat.le_max_right ..))⟩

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
-- § 6b  BoundedConfig Lattice
-- ============================================================

instance (sb : SourceBounds) : LE (BoundedConfig sb) where
  le a b := a.config ≤ b.config

instance (sb : SourceBounds) : PartialOrder (BoundedConfig sb) where
  le_refl a :=
    show LimitProfile.Relaxes _ _ from LimitProfile.Relaxes.refl _
  le_trans _ _ _ hab hbc :=
    show LimitProfile.Relaxes _ _ from LimitProfile.Relaxes.trans hbc hab
  le_antisymm _ _ hab hba := by
    have := LimitProfile.le_antisymm hab hba
    cases ‹BoundedConfig sb›; cases ‹BoundedConfig sb›
    simp_all

instance (sb : SourceBounds) : Lattice (BoundedConfig sb) where
  sup := BoundedConfig.join
  inf := BoundedConfig.meet
  le_sup_left a b :=
    show (BoundedConfig.join a b).config.Relaxes a.config from ⟨
      Nat.le_max_left .., Nat.le_max_left .., Nat.le_max_left ..,
      Nat.le_max_left .., Nat.le_max_left .., Nat.le_max_left ..,
      Nat.le_max_left .., Nat.le_max_left .., Nat.le_max_left ..,
      Nat.le_max_left .., Nat.le_max_left .., Nat.le_max_left ..,
      Nat.le_max_left ..⟩
  le_sup_right a b :=
    show (BoundedConfig.join a b).config.Relaxes b.config from ⟨
      Nat.le_max_right .., Nat.le_max_right .., Nat.le_max_right ..,
      Nat.le_max_right .., Nat.le_max_right .., Nat.le_max_right ..,
      Nat.le_max_right .., Nat.le_max_right .., Nat.le_max_right ..,
      Nat.le_max_right .., Nat.le_max_right .., Nat.le_max_right ..,
      Nat.le_max_right ..⟩
  sup_le _ _ _ hac hbc :=
    show LimitProfile.Relaxes _ (BoundedConfig.join _ _).config from ⟨
      Nat.max_le_of_le_of_le hac.length hbc.length,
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
  inf_le_left a b :=
    show LimitProfile.Relaxes _ (BoundedConfig.meet a b).config from ⟨
      Nat.min_le_left .., Nat.min_le_left .., Nat.min_le_left ..,
      Nat.min_le_left .., Nat.min_le_left .., Nat.min_le_left ..,
      Nat.min_le_left .., Nat.min_le_left .., Nat.min_le_left ..,
      Nat.min_le_left .., Nat.min_le_left .., Nat.min_le_left ..,
      Nat.min_le_left ..⟩
  inf_le_right a b :=
    show LimitProfile.Relaxes _ (BoundedConfig.meet a b).config from ⟨
      Nat.min_le_right .., Nat.min_le_right .., Nat.min_le_right ..,
      Nat.min_le_right .., Nat.min_le_right .., Nat.min_le_right ..,
      Nat.min_le_right .., Nat.min_le_right .., Nat.min_le_right ..,
      Nat.min_le_right .., Nat.min_le_right .., Nat.min_le_right ..,
      Nat.min_le_right ..⟩
  le_inf _ _ _ hca hcb :=
    show (BoundedConfig.meet _ _).config.Relaxes _ from ⟨
      Nat.le_min_of_le_of_le hca.length hcb.length,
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

instance (sb : SourceBounds) : DistribLattice (BoundedConfig sb) where
  le_sup_inf _ _ _ := by
    show (BoundedConfig.join _ (BoundedConfig.meet _ _)).config.Relaxes
         ((BoundedConfig.join _ _).meet (BoundedConfig.join _ _)).config
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [BoundedConfig.join, BoundedConfig.meet] <;> omega

-- ============================================================
-- § 7  Security Hardening Profile
-- ============================================================

/-- A partial per-field runtime override for `LimitProfile` values.
    Each `none` field means "not specified; use the base profile's value."
    Fields that ARE specified replace the base value.

    This is the right representation for security or deployment
    configurations that deliberately tighten some limits while leaving
    others at their compile-time defaults.

    Note: `hard` limits (joinTableCap/BMS) are not adjustable at runtime
    and are not part of this structure. -/
structure RuntimeOverride where
  length : Option Nat := none
  sqlLength : Option Nat := none
  column : Option Nat := none
  exprDepth : Option Nat := none
  compoundSelect : Option Nat := none
  vdbeOp : Option Nat := none
  functionArg : Option Nat := none
  attached : Option Nat := none
  likePatternLength : Option Nat := none
  variableNumber : Option Nat := none
  triggerDepth : Option Nat := none
  workerThreads : Option Nat := none
  deriving DecidableEq, Repr

/-- Apply a runtime override to a base profile. Each `some v` field
    replaces the base value; `none` fields are inherited. Hard limits
    are always inherited from the base. -/
def RuntimeOverride.apply (ov : RuntimeOverride) (base : LimitProfile) : LimitProfile where
  length := ov.length.getD base.length
  sqlLength := ov.sqlLength.getD base.sqlLength
  column := ov.column.getD base.column
  exprDepth := ov.exprDepth.getD base.exprDepth
  compoundSelect := ov.compoundSelect.getD base.compoundSelect
  vdbeOp := ov.vdbeOp.getD base.vdbeOp
  functionArg := ov.functionArg.getD base.functionArg
  attached := ov.attached.getD base.attached
  likePatternLength := ov.likePatternLength.getD base.likePatternLength
  variableNumber := ov.variableNumber.getD base.variableNumber
  triggerDepth := ov.triggerDepth.getD base.triggerDepth
  workerThreads := ov.workerThreads.getD base.workerThreads
  hard := base.hard

/-- Suggested runtime limits from <https://www.sqlite.org/security.html>
    for applications that process untrusted SQL or database files.

    Each `some v` field is a value recommended by the security page.
    Fields not addressed by the security page are `none` and are NOT
    attributed to the security guidance.

    **`workerThreads`** is not mentioned on the security page.

    **`attached := some 0`** means "disallow ATTACH entirely." This is
    `zeroIsLiteral` — a real restrictive value, not disabled.

    **`exprDepth := some 10`** and **`compoundSelect := some 3`** are
    positive, so both raw and effective semantics agree (no 0-disabled
    ambiguity).

    The security page also recommends build-time options and non-numeric
    runtime defenses (see documentation below); those are not representable
    as `sqlite3_limit()` values and are not included here.

    Note: the security page shows `VARIABLE_NUMBER` default as 999,
    reflecting the historical pre-3.9.0 default; `src/sqliteLimit.h`
    sets `SQLITE_MAX_VARIABLE_NUMBER = 32766` since at least 3.46.1.
    The recommended security value of 10 applies regardless.

    Ref: <https://www.sqlite.org/security.html> -/
def securityRuntimeLimits : RuntimeOverride where
  length := some 1000000
  sqlLength := some 100000
  column := some 100
  exprDepth := some 10
  compoundSelect := some 3
  vdbeOp := some 25000
  functionArg := some 8
  attached := some 0
  likePatternLength := some 50
  variableNumber := some 10
  triggerDepth := some 10

/-- The security-hardened profile: suggested `sqlite3_limit()` values
    from <https://www.sqlite.org/security.html> applied to the
    standard SQLite 3.46.1 defaults.

    **This profile alone does not provide security.** The security page
    also recommends:

    * **Build-time options:** `-DSQLITE_PRINTF_PRECISION_LIMIT=100000`,
      `-DSQLITE_TRUSTED_SCHEMA=0`, `-DSQLITE_ENABLE_MEMSYS5` with
      `sqlite3_config(SQLITE_CONFIG_HEAP, ...)`.
    * **Runtime DBCONFIG flags:** `SQLITE_DBCONFIG_DEFENSIVE`,
      `SQLITE_DBCONFIG_TRUSTED_SCHEMA` off, `SQLITE_DBCONFIG_ENABLE_TRIGGER`
      off if unused, `SQLITE_DBCONFIG_ENABLE_VIEW` off if unused.
    * **Non-numeric defenses:** `sqlite3_set_authorizer()`,
      `sqlite3_progress_handler()` / `sqlite3_interrupt()`,
      `sqlite3_hard_heap_limit64()`, `PRAGMA integrity_check`,
      `PRAGMA cell_size_check=ON`, `PRAGMA mmap_size=0`.

    The security page may also reference limit categories
    (`SQLITE_LIMIT_PARSER_DEPTH`, `SQLITE_LIMIT_SCHEMA`) not present
    in older SQLite versions; those are not modeled in `LimitId`.

    Ref: <https://www.sqlite.org/security.html> -/
def LimitProfile.security3461 : LimitProfile :=
  securityRuntimeLimits.apply .default

/-- The security profile tightens every limit relative to the defaults:
    `security3461 ≤ default`. -/
theorem LimitProfile.security_le_default :
    LimitProfile.security3461 ≤ LimitProfile.default := by decide

/-- The security profile is source-admissible for SQLite 3.46.1. -/
theorem LimitProfile.security_sourceAdmissible :
    LimitProfile.security3461.SourceAdmissible .sqlite3461 := by decide

/-- The security profile is also source-admissible for SQLite 3.51.0. -/
theorem LimitProfile.security_sourceAdmissible_3510 :
    LimitProfile.security3461.SourceAdmissible .sqlite3510 := by decide

/-- The security profile as a `BoundedConfig`. -/
def BoundedConfig.security3461 : BoundedConfig .sqlite3461 :=
  ⟨.security3461, LimitProfile.security_sourceAdmissible⟩

-- ============================================================
-- § 8  Boundary, Security and Notation Examples
-- ============================================================

section Examples

-- ---- Source-admissibility boundaries ----

/-- Column bound 32767 is source-admissible (at the `#if` cap). -/
example : ({ column := 32767 } : LimitProfile).SourceAdmissible .sqlite3461 := by decide

/-- Column bound 32768 is NOT source-admissible (exceeds the `#if` cap). -/
example : ¬ ({ column := 32768 } : LimitProfile).SourceAdmissible .sqlite3461 := by
  intro ⟨_, _, h, _⟩; simp [SourceBounds.sqlite3461] at h

/-- Function-arg bound 127 is admissible for 3.46.1 (at the `#if` cap). -/
example : ({ functionArg := 127 } : LimitProfile).SourceAdmissible .sqlite3461 := by decide

/-- Function-arg bound 128 is NOT admissible for 3.46.1. -/
example : ¬ ({ functionArg := 128 } : LimitProfile).SourceAdmissible .sqlite3461 := by
  intro ⟨_, _, _, _, _, h, _⟩; simp [SourceBounds.sqlite3461] at h

/-- Function-arg bound 128 IS admissible for 3.51.0 (cap widened to 32767). -/
example : ({ functionArg := 128 } : LimitProfile).SourceAdmissible .sqlite3510 := by decide

/-- Function-arg bound 32767 is admissible for 3.51.0. -/
example : ({ functionArg := 32767 } : LimitProfile).SourceAdmissible .sqlite3510 := by decide

/-- Function-arg bound 32768 is NOT admissible for 3.51.0. -/
example : ¬ ({ functionArg := 32768 } : LimitProfile).SourceAdmissible .sqlite3510 := by
  intro ⟨_, _, _, _, _, h, _⟩; simp [SourceBounds.sqlite3510] at h

/-- Attached bound 125 is admissible (at the `#if` cap). -/
example : ({ attached := 125 } : LimitProfile).SourceAdmissible .sqlite3461 := by decide

/-- Attached bound 126 is NOT admissible. -/
example : ¬ ({ attached := 126 } : LimitProfile).SourceAdmissible .sqlite3461 := by
  intro ⟨_, _, _, _, _, _, h, _⟩; simp [SourceBounds.sqlite3461] at h

/-- Worker threads bound 50 is admissible. -/
example : ({ workerThreads := 50 } : LimitProfile).SourceAdmissible .sqlite3461 := by decide

/-- Worker threads bound 51 is NOT admissible. -/
example : ¬ ({ workerThreads := 51 } : LimitProfile).SourceAdmissible .sqlite3461 := by
  intro ⟨_, _, _, _, _, _, _, _, _, _, h, _⟩; simp [SourceBounds.sqlite3461] at h

/-- Cross-field constraint: sqlLength > length is rejected. -/
example : ¬ ({ length := 500, sqlLength := 600 } : LimitProfile).SourceAdmissible .sqlite3461 := by
  intro ⟨_, _, _, _, _, _, _, _, _, _, _, h⟩; simp at h

-- ---- Zero-disabled semantics ----

example : effectiveBound .zeroDisables 0 = none := rfl
example : effectiveBound .zeroDisables 1000 = some 1000 := rfl
example : effectiveBound .zeroIsLiteral 0 = some 0 := rfl
example : checkEffective (some 999999) none = true := rfl

-- ---- Security profile projections ----

/-- The security profile sets column to 100 (from default 2000). -/
example : LimitProfile.security3461.column = 100 := rfl

/-- The security profile sets exprDepth to 10 (from default 1000). -/
example : LimitProfile.security3461.exprDepth = 10 := rfl

/-- The security profile disables ATTACH (attached = 0). -/
example : LimitProfile.security3461.attached = 0 := rfl

/-- workerThreads is not overridden → inherits default (0). -/
example : LimitProfile.security3461.workerThreads = 0 := rfl

/-- joinTableCap is hard, not adjustable → inherits (64). -/
example : LimitProfile.security3461.hard.joinTableCap = 64 := rfl

-- ---- Lattice notation and simp examples ----

/-- `⊓` is pointwise min; `⊔` is pointwise max. -/
example (a b : LimitProfile) : a ⊓ b ≤ a := inf_le_left
example (a b : LimitProfile) : a ≤ a ⊔ b := le_sup_left

/-- `⊥` is the all-zeros profile. -/
example (a : LimitProfile) : ⊥ ≤ a := bot_le
example : (⊥ : LimitProfile).column = 0 := rfl

/-- LE and Relaxes correspond. -/
example (a b : LimitProfile) (h : a ≤ b) : b.Relaxes a := h
example (a b : LimitProfile) (h : b.Relaxes a) : a ≤ b := h

/-- Lattice commutativity (from Mathlib). -/
example (a b : LimitProfile) : a ⊓ b = b ⊓ a := @inf_comm LimitProfile _ a b
example (a b : LimitProfile) : a ⊔ b = b ⊔ a := @sup_comm LimitProfile _ a b

/-- Lattice associativity (from Mathlib). -/
example (a b c : LimitProfile) : a ⊓ b ⊓ c = a ⊓ (b ⊓ c) :=
  @inf_assoc LimitProfile _ a b c
example (a b c : LimitProfile) : a ⊔ b ⊔ c = a ⊔ (b ⊔ c) :=
  @sup_assoc LimitProfile _ a b c

/-- Distributivity (from Mathlib). -/
example (a b c : LimitProfile) : a ⊓ (b ⊔ c) = a ⊓ b ⊔ a ⊓ c :=
  @inf_sup_left LimitProfile _ a b c

/-- Fieldwise simp: ⊓ projections reduce to Nat.min. -/
example (a b : LimitProfile) (h : a.column ≤ 100) : (a ⊓ b).column ≤ 100 := by simp; omega

/-- Security ⊓ default = security (security is below default). -/
example : LimitProfile.security3461 ⊓ .default = .security3461 :=
  inf_eq_left.mpr LimitProfile.security_le_default

/-- BoundedConfig lattice: meet preserves the tighter profile. -/
example : (BoundedConfig.meet .security3461 .default).config
    = LimitProfile.security3461 := by
  simp [BoundedConfig.meet]
  exact inf_eq_left.mpr LimitProfile.security_le_default

end Examples

end Silmaril.SQLite.Limits
