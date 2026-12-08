module

public import Mathlib.Order.Lattice
public import Mathlib.Order.BoundedOrder.Basic
public import Mathlib.Order.WithBot
public import Silmaril.Semantics.SQLite.Limits.Defs

/-!
# SQLite Limit Configuration: Semantic Lattice, Compile-Time Encoding and Security

## Two representations

* **`LimitProfile`** — raw `Nat` encoding: compile-time macro values as
  stored in `sqlite3_limit()` / `src/sqliteLimit.h`. The ordinary numeric
  order on `Nat` does **not** reflect restrictiveness for the 4
  zero-disabled fields (`exprDepth`, `compoundSelect`, `vdbeOp`,
  `triggerDepth`), where compile-time 0 means "checking code not compiled"
  = no limit. Registered with `PartialOrder` only (no `Lattice` / `⊓`/`⊔`);
  `meet`/`join`/`zero` are plain functions, not typeclass notation.

* **`SemanticProfile`** — the **main Mathlib lattice**. Zero-disabled
  fields use `WithTop ℕ` where `⊤` = no limit (most permissive). The
  lattice order on `SemanticProfile` correctly reflects restrictiveness:
  - `PartialOrder` — componentwise `≤`
  - `Lattice` — `⊓` = componentwise min, `⊔` = componentwise max
  - `DistribLattice` — each coordinate is linear
  - `OrderBot` — `⊥` = all-zeros / `some 0` (most restrictive)
  - No `OrderTop` / `CompleteLattice` — `Nat` fields have no top

## Compile-time encoding

`compileEncode : Nat → WithTop ℕ` maps `0 ↦ ⊤`, `n+1 ↦ ↑(n+1)`.
`compileDecode : WithTop ℕ → Nat` maps `⊤ ↦ 0`, `↑n ↦ n`.

Roundtrip: `decode ∘ encode = id` on all of `ℕ`.
`encode ∘ decode = id` on `{⊤} ∪ {↑n | 0 < n}` — the image of `encode`.
`encode ∘ decode (↑0) = ⊤ ≠ ↑0`: finite 0 is a valid **runtime** limit
in a build with checking enabled, but cannot be produced by compile-time
encoding (compile 0 means disabled). Encode is NOT monotone:
`0 ≤ 1` but `encode(0) = ⊤ > ↑1 = encode(1)`.

## Expr depth: compile-time vs runtime

SQLite 3.51.0 `src/expr.c` `sqlite3ExprCheckHeight` is compiled only
when `SQLITE_MAX_EXPR_DEPTH > 0` (`#if SQLITE_MAX_EXPR_DEPTH>0`). Inside
the function, the check is `if(nHeight > mxHeight)` with **no** zero guard.
Consequences:
- Compile-time 0 → function not compiled → no enforcement → `⊤`
- Compile-time n > 0 → function exists → runtime limit is `sqlite3_limit()`
  value, where runtime 0 = finite 0 = most restrictive (not disabled)
- Cannot enable checking at runtime in a compile-time-disabled build

The same `#if>0` / no-runtime-guard pattern applies to `compoundSelect`
(`src/select.c`), `vdbeOp` (`src/vdbe.c`), `triggerDepth` (`src/vdbeaux.c`).

## Other modules

* **Source-admissibility** — documented `#if` compile-time bounds
* **Zero-disabled semantics** — `effectiveBound`/`checkEffective`
* **Security hardening** — partial `RuntimeOverride` from
  <https://www.sqlite.org/security.html>
* **`BoundedConfig`** — raw subtype closed under meet/join

## Reference

* SQLite 3.46.1 / 3.51.0 limits: <https://www.sqlite.org/limits.html>
* SQLite security: <https://www.sqlite.org/security.html>
* `src/sqliteLimit.h`: compile-time defaults and `#if` bounds
* `src/main.c`: `aHardLimit[]`, `sqlite3_limit()` clipping behavior
* `src/expr.c` `sqlite3ExprCheckHeight`: `#if SQLITE_MAX_EXPR_DEPTH>0`,
  then `if(nHeight>mxHeight)` — no runtime zero guard
* `src/select.c`, `src/vdbe.c`, `src/vdbeaux.c`: same `#if>0` pattern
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

instance : Min LimitProfile where min := LimitProfile.meet
instance : Max LimitProfile where max := LimitProfile.join

/-- The all-zeros profile: every field is 0, `hard.joinTableCap = 0`.
    **Raw encoding minimum.** For the 4 zero-disabled fields, compile-time
    0 means "disabled" (no enforcement), which is semantically ⊤ (most
    permissive). See `SemanticProfile` for the correct restrictiveness order.
    Not registered as `⊥`: raw `Nat` 0 ≠ semantic bottom. -/
def LimitProfile.zero : LimitProfile where
  length := 0; sqlLength := 0; column := 0; exprDepth := 0
  compoundSelect := 0; vdbeOp := 0; functionArg := 0; attached := 0
  likePatternLength := 0; variableNumber := 0; triggerDepth := 0
  workerThreads := 0; hard := { joinTableCap := 0 }

-- ============================================================
-- § 2b  Raw Meet/Join Properties
-- ============================================================

/-- Componentwise min is a lower bound on the left. -/
theorem LimitProfile.meet_le_left (a b : LimitProfile) : a.meet b ≤ a :=
  show a.Relaxes (a.meet b) from ⟨
    Nat.min_le_left .., Nat.min_le_left .., Nat.min_le_left ..,
    Nat.min_le_left .., Nat.min_le_left .., Nat.min_le_left ..,
    Nat.min_le_left .., Nat.min_le_left .., Nat.min_le_left ..,
    Nat.min_le_left .., Nat.min_le_left .., Nat.min_le_left ..,
    Nat.min_le_left ..⟩

/-- Componentwise min is a lower bound on the right. -/
theorem LimitProfile.meet_le_right (a b : LimitProfile) : a.meet b ≤ b :=
  show b.Relaxes (a.meet b) from ⟨
    Nat.min_le_right .., Nat.min_le_right .., Nat.min_le_right ..,
    Nat.min_le_right .., Nat.min_le_right .., Nat.min_le_right ..,
    Nat.min_le_right .., Nat.min_le_right .., Nat.min_le_right ..,
    Nat.min_le_right .., Nat.min_le_right .., Nat.min_le_right ..,
    Nat.min_le_right ..⟩

/-- Componentwise min is the greatest lower bound. -/
theorem LimitProfile.le_meet {c a b : LimitProfile}
    (hca : c ≤ a) (hcb : c ≤ b) : c ≤ a.meet b :=
  show (a.meet b).Relaxes c from ⟨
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

/-- Componentwise max is an upper bound on the left. -/
theorem LimitProfile.le_max_left (a b : LimitProfile) : a ≤ a.join b :=
  show (a.join b).Relaxes a from ⟨
    Nat.le_max_left .., Nat.le_max_left .., Nat.le_max_left ..,
    Nat.le_max_left .., Nat.le_max_left .., Nat.le_max_left ..,
    Nat.le_max_left .., Nat.le_max_left .., Nat.le_max_left ..,
    Nat.le_max_left .., Nat.le_max_left .., Nat.le_max_left ..,
    Nat.le_max_left ..⟩

/-- Componentwise max is an upper bound on the right. -/
theorem LimitProfile.le_max_right (a b : LimitProfile) : b ≤ a.join b :=
  show (a.join b).Relaxes b from ⟨
    Nat.le_max_right .., Nat.le_max_right .., Nat.le_max_right ..,
    Nat.le_max_right .., Nat.le_max_right .., Nat.le_max_right ..,
    Nat.le_max_right .., Nat.le_max_right .., Nat.le_max_right ..,
    Nat.le_max_right .., Nat.le_max_right .., Nat.le_max_right ..,
    Nat.le_max_right ..⟩

/-- Componentwise max is the least upper bound. -/
theorem LimitProfile.max_le {a b c : LimitProfile}
    (hac : a ≤ c) (hbc : b ≤ c) : a.join b ≤ c :=
  show c.Relaxes (a.join b) from ⟨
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

-- ============================================================
-- § 2c  Fieldwise Simp Lemmas (raw meet/join/zero)
-- ============================================================

@[simp] theorem LimitProfile.meet_length (a b : LimitProfile) : (a.meet b).length = min a.length b.length := rfl
@[simp] theorem LimitProfile.meet_sqlLength (a b : LimitProfile) : (a.meet b).sqlLength = min a.sqlLength b.sqlLength := rfl
@[simp] theorem LimitProfile.meet_column (a b : LimitProfile) : (a.meet b).column = min a.column b.column := rfl
@[simp] theorem LimitProfile.meet_exprDepth (a b : LimitProfile) : (a.meet b).exprDepth = min a.exprDepth b.exprDepth := rfl
@[simp] theorem LimitProfile.meet_compoundSelect (a b : LimitProfile) : (a.meet b).compoundSelect = min a.compoundSelect b.compoundSelect := rfl
@[simp] theorem LimitProfile.meet_vdbeOp (a b : LimitProfile) : (a.meet b).vdbeOp = min a.vdbeOp b.vdbeOp := rfl
@[simp] theorem LimitProfile.meet_functionArg (a b : LimitProfile) : (a.meet b).functionArg = min a.functionArg b.functionArg := rfl
@[simp] theorem LimitProfile.meet_attached (a b : LimitProfile) : (a.meet b).attached = min a.attached b.attached := rfl
@[simp] theorem LimitProfile.meet_likePatternLength (a b : LimitProfile) : (a.meet b).likePatternLength = min a.likePatternLength b.likePatternLength := rfl
@[simp] theorem LimitProfile.meet_variableNumber (a b : LimitProfile) : (a.meet b).variableNumber = min a.variableNumber b.variableNumber := rfl
@[simp] theorem LimitProfile.meet_triggerDepth (a b : LimitProfile) : (a.meet b).triggerDepth = min a.triggerDepth b.triggerDepth := rfl
@[simp] theorem LimitProfile.meet_workerThreads (a b : LimitProfile) : (a.meet b).workerThreads = min a.workerThreads b.workerThreads := rfl
@[simp] theorem LimitProfile.meet_joinTableCap (a b : LimitProfile) : (a.meet b).hard.joinTableCap = min a.hard.joinTableCap b.hard.joinTableCap := rfl

@[simp] theorem LimitProfile.join_length (a b : LimitProfile) : (a.join b).length = max a.length b.length := rfl
@[simp] theorem LimitProfile.join_sqlLength (a b : LimitProfile) : (a.join b).sqlLength = max a.sqlLength b.sqlLength := rfl
@[simp] theorem LimitProfile.join_column (a b : LimitProfile) : (a.join b).column = max a.column b.column := rfl
@[simp] theorem LimitProfile.join_exprDepth (a b : LimitProfile) : (a.join b).exprDepth = max a.exprDepth b.exprDepth := rfl
@[simp] theorem LimitProfile.join_compoundSelect (a b : LimitProfile) : (a.join b).compoundSelect = max a.compoundSelect b.compoundSelect := rfl
@[simp] theorem LimitProfile.join_vdbeOp (a b : LimitProfile) : (a.join b).vdbeOp = max a.vdbeOp b.vdbeOp := rfl
@[simp] theorem LimitProfile.join_functionArg (a b : LimitProfile) : (a.join b).functionArg = max a.functionArg b.functionArg := rfl
@[simp] theorem LimitProfile.join_attached (a b : LimitProfile) : (a.join b).attached = max a.attached b.attached := rfl
@[simp] theorem LimitProfile.join_likePatternLength (a b : LimitProfile) : (a.join b).likePatternLength = max a.likePatternLength b.likePatternLength := rfl
@[simp] theorem LimitProfile.join_variableNumber (a b : LimitProfile) : (a.join b).variableNumber = max a.variableNumber b.variableNumber := rfl
@[simp] theorem LimitProfile.join_triggerDepth (a b : LimitProfile) : (a.join b).triggerDepth = max a.triggerDepth b.triggerDepth := rfl
@[simp] theorem LimitProfile.join_workerThreads (a b : LimitProfile) : (a.join b).workerThreads = max a.workerThreads b.workerThreads := rfl
@[simp] theorem LimitProfile.join_joinTableCap (a b : LimitProfile) : (a.join b).hard.joinTableCap = max a.hard.joinTableCap b.hard.joinTableCap := rfl

@[simp] theorem LimitProfile.zero_length : LimitProfile.zero.length = 0 := rfl
@[simp] theorem LimitProfile.zero_sqlLength : LimitProfile.zero.sqlLength = 0 := rfl
@[simp] theorem LimitProfile.zero_column : LimitProfile.zero.column = 0 := rfl
@[simp] theorem LimitProfile.zero_exprDepth : LimitProfile.zero.exprDepth = 0 := rfl
@[simp] theorem LimitProfile.zero_compoundSelect : LimitProfile.zero.compoundSelect = 0 := rfl
@[simp] theorem LimitProfile.zero_functionArg : LimitProfile.zero.functionArg = 0 := rfl
@[simp] theorem LimitProfile.zero_variableNumber : LimitProfile.zero.variableNumber = 0 := rfl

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
-- § 3a  Compile-Time Encoding: Nat ↔ WithTop ℕ
-- ============================================================

/-- Compile-time encoding for zero-disabled limit fields.
    `0 ↦ ⊤` (checking code not compiled, no enforcement),
    `n+1 ↦ ↑(n+1)` (finite limit).

    This is NOT monotone: `0 ≤ 1` in `ℕ` but `⊤ > ↑1` in `WithTop ℕ`.
    That non-monotonicity is exactly why the raw `ℕ` order on these fields
    does not reflect restrictiveness. -/
def compileEncode (n : ℕ) : WithTop ℕ := if n = 0 then ⊤ else ↑n

/-- Decode from semantic to raw compile-time representation.
    `⊤ ↦ 0` (disabled), `↑n ↦ n`. -/
def compileDecode : WithTop ℕ → ℕ
  | none => 0        -- ⊤ → 0
  | some n => n      -- ↑n → n

/-- `decode ∘ encode = id` on all of `ℕ`: every raw value roundtrips. -/
theorem compileDecode_encode (n : ℕ) : compileDecode (compileEncode n) = n := by
  simp only [compileEncode]
  split
  · next h => simp only [compileDecode]; exact h.symm
  · simp [compileDecode]

/-- `encode ∘ decode = id` for `⊤`. -/
theorem compileEncode_decode_top : compileEncode (compileDecode ⊤) = ⊤ := by
  simp [compileEncode, compileDecode]

/-- `encode ∘ decode = id` for positive finite values (the image of `encode`). -/
theorem compileEncode_decode_pos {n : ℕ} (hn : 0 < n) :
    compileEncode (compileDecode (↑n : WithTop ℕ)) = ↑n := by
  unfold compileDecode compileEncode
  simp only [ite_eq_right_iff]
  omega

/-- `encode(decode(↑0)) = ⊤ ≠ ↑0`: finite 0 is a valid runtime limit
    in a build with checking enabled, but `compile 0` means disabled.
    This is the excluded case in the roundtrip. -/
theorem compileEncode_decode_zero :
    compileEncode (compileDecode (↑(0 : ℕ) : WithTop ℕ)) = ⊤ := by
  simp [compileEncode, compileDecode]

/-- `compileEncode` is NOT monotone: `0 ≤ 1` but `encode(0) = ⊤ > ↑1`. -/
theorem compileEncode_not_monotone :
    ¬ ∀ a b : ℕ, a ≤ b → compileEncode a ≤ compileEncode b := by
  intro h
  have := h 0 1 (Nat.zero_le 1)
  simp [compileEncode] at this

-- ============================================================
-- § 3b  Semantic Limit Profile
-- ============================================================

/-- Semantic limit profile where the lattice order reflects restrictiveness.

    The 4 zero-disabled fields (`exprDepth`, `compoundSelect`, `vdbeOp`,
    `triggerDepth`) use `WithTop ℕ`:
    * `⊤` = no limit (compile-time disabled, most permissive)
    * `↑n` = finite limit `n` (smaller = more restrictive)

    All other fields use plain `ℕ` with the natural order.

    This is the **main Mathlib lattice**: its `⊓`/`⊔`/`≤` correctly model
    restrictiveness. `LimitProfile` is the raw encoding; convert with
    `LimitProfile.toSemantic` / `SemanticProfile.toRaw`. -/
structure SemanticProfile where
  length : ℕ
  sqlLength : ℕ
  column : ℕ
  exprDepth : WithTop ℕ
  compoundSelect : WithTop ℕ
  vdbeOp : WithTop ℕ
  functionArg : ℕ
  attached : ℕ
  likePatternLength : ℕ
  variableNumber : ℕ
  triggerDepth : WithTop ℕ
  workerThreads : ℕ
  hard : HardLimits
  deriving DecidableEq, Repr

/-- Componentwise `≤` reflecting restrictiveness: `a ≤ b` means `b` is
    at least as permissive as `a` for every field. -/
structure SemanticProfile.Relaxes (wider stricter : SemanticProfile) : Prop where
  length : stricter.length ≤ wider.length
  sqlLength : stricter.sqlLength ≤ wider.sqlLength
  column : stricter.column ≤ wider.column
  exprDepth : stricter.exprDepth ≤ wider.exprDepth
  compoundSelect : stricter.compoundSelect ≤ wider.compoundSelect
  vdbeOp : stricter.vdbeOp ≤ wider.vdbeOp
  functionArg : stricter.functionArg ≤ wider.functionArg
  attached : stricter.attached ≤ wider.attached
  likePatternLength : stricter.likePatternLength ≤ wider.likePatternLength
  variableNumber : stricter.variableNumber ≤ wider.variableNumber
  triggerDepth : stricter.triggerDepth ≤ wider.triggerDepth
  workerThreads : stricter.workerThreads ≤ wider.workerThreads
  joinTableCap : stricter.hard.joinTableCap ≤ wider.hard.joinTableCap

instance : LE SemanticProfile where le a b := b.Relaxes a

instance (a b : SemanticProfile) : Decidable (b.Relaxes a) :=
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

instance (a b : SemanticProfile) : Decidable (a ≤ b) :=
  inferInstanceAs (Decidable (b.Relaxes a))

instance : PartialOrder SemanticProfile where
  le_refl a := ⟨le_refl _, le_refl _, le_refl _, le_refl _, le_refl _,
    le_refl _, le_refl _, le_refl _, le_refl _, le_refl _, le_refl _,
    le_refl _, le_refl _⟩
  le_trans _ _ _ hab hbc := ⟨le_trans hab.length hbc.length,
    le_trans hab.sqlLength hbc.sqlLength, le_trans hab.column hbc.column,
    le_trans hab.exprDepth hbc.exprDepth,
    le_trans hab.compoundSelect hbc.compoundSelect,
    le_trans hab.vdbeOp hbc.vdbeOp, le_trans hab.functionArg hbc.functionArg,
    le_trans hab.attached hbc.attached,
    le_trans hab.likePatternLength hbc.likePatternLength,
    le_trans hab.variableNumber hbc.variableNumber,
    le_trans hab.triggerDepth hbc.triggerDepth,
    le_trans hab.workerThreads hbc.workerThreads,
    le_trans hab.joinTableCap hbc.joinTableCap⟩
  le_antisymm a b hab hba := by
    have e1 := le_antisymm hab.length hba.length
    have e2 := le_antisymm hab.sqlLength hba.sqlLength
    have e3 := le_antisymm hab.column hba.column
    have e4 := le_antisymm hab.exprDepth hba.exprDepth
    have e5 := le_antisymm hab.compoundSelect hba.compoundSelect
    have e6 := le_antisymm hab.vdbeOp hba.vdbeOp
    have e7 := le_antisymm hab.functionArg hba.functionArg
    have e8 := le_antisymm hab.attached hba.attached
    have e9 := le_antisymm hab.likePatternLength hba.likePatternLength
    have e10 := le_antisymm hab.variableNumber hba.variableNumber
    have e11 := le_antisymm hab.triggerDepth hba.triggerDepth
    have e12 := le_antisymm hab.workerThreads hba.workerThreads
    have e13 := le_antisymm hab.joinTableCap hba.joinTableCap
    rcases a with ⟨_, _, _, _, _, _, _, _, _, _, _, _, ⟨_⟩⟩
    rcases b with ⟨_, _, _, _, _, _, _, _, _, _, _, _, ⟨_⟩⟩
    simp_all

/-- Componentwise min. For `WithTop ℕ` fields, `min ⊤ x = x`. -/
def SemanticProfile.meet (a b : SemanticProfile) : SemanticProfile where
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
  hard := ⟨min a.hard.joinTableCap b.hard.joinTableCap⟩

/-- Componentwise max. For `WithTop ℕ` fields, `max ⊤ x = ⊤`. -/
def SemanticProfile.join (a b : SemanticProfile) : SemanticProfile where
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
  hard := ⟨max a.hard.joinTableCap b.hard.joinTableCap⟩

instance : Lattice SemanticProfile where
  sup := SemanticProfile.join
  inf := SemanticProfile.meet
  le_sup_left _ _ :=
    show (SemanticProfile.join _ _).Relaxes _ from
    ⟨le_max_left .., le_max_left .., le_max_left ..,
     le_max_left .., le_max_left .., le_max_left ..,
     le_max_left .., le_max_left .., le_max_left ..,
     le_max_left .., le_max_left .., le_max_left ..,
     le_max_left ..⟩
  le_sup_right _ _ :=
    show (SemanticProfile.join _ _).Relaxes _ from
    ⟨le_max_right .., le_max_right .., le_max_right ..,
     le_max_right .., le_max_right .., le_max_right ..,
     le_max_right .., le_max_right .., le_max_right ..,
     le_max_right .., le_max_right .., le_max_right ..,
     le_max_right ..⟩
  sup_le _ _ _ hac hbc :=
    show SemanticProfile.Relaxes _ (SemanticProfile.join _ _) from
    ⟨max_le hac.length hbc.length,
     max_le hac.sqlLength hbc.sqlLength,
     max_le hac.column hbc.column,
     max_le hac.exprDepth hbc.exprDepth,
     max_le hac.compoundSelect hbc.compoundSelect,
     max_le hac.vdbeOp hbc.vdbeOp,
     max_le hac.functionArg hbc.functionArg,
     max_le hac.attached hbc.attached,
     max_le hac.likePatternLength hbc.likePatternLength,
     max_le hac.variableNumber hbc.variableNumber,
     max_le hac.triggerDepth hbc.triggerDepth,
     max_le hac.workerThreads hbc.workerThreads,
     max_le hac.joinTableCap hbc.joinTableCap⟩
  inf_le_left _ _ :=
    show SemanticProfile.Relaxes _ (SemanticProfile.meet _ _) from
    ⟨min_le_left .., min_le_left .., min_le_left ..,
     min_le_left .., min_le_left .., min_le_left ..,
     min_le_left .., min_le_left .., min_le_left ..,
     min_le_left .., min_le_left .., min_le_left ..,
     min_le_left ..⟩
  inf_le_right _ _ :=
    show SemanticProfile.Relaxes _ (SemanticProfile.meet _ _) from
    ⟨min_le_right .., min_le_right .., min_le_right ..,
     min_le_right .., min_le_right .., min_le_right ..,
     min_le_right .., min_le_right .., min_le_right ..,
     min_le_right .., min_le_right .., min_le_right ..,
     min_le_right ..⟩
  le_inf _ _ _ hca hcb :=
    show (SemanticProfile.meet _ _).Relaxes _ from
    ⟨le_min hca.length hcb.length,
     le_min hca.sqlLength hcb.sqlLength,
     le_min hca.column hcb.column,
     le_min hca.exprDepth hcb.exprDepth,
     le_min hca.compoundSelect hcb.compoundSelect,
     le_min hca.vdbeOp hcb.vdbeOp,
     le_min hca.functionArg hcb.functionArg,
     le_min hca.attached hcb.attached,
     le_min hca.likePatternLength hcb.likePatternLength,
     le_min hca.variableNumber hcb.variableNumber,
     le_min hca.triggerDepth hcb.triggerDepth,
     le_min hca.workerThreads hcb.workerThreads,
     le_min hca.joinTableCap hcb.joinTableCap⟩

instance : DistribLattice SemanticProfile where
  le_sup_inf _ _ _ := by
    show (SemanticProfile.join _ (SemanticProfile.meet _ _)).Relaxes
         (SemanticProfile.meet (SemanticProfile.join _ _) (SemanticProfile.join _ _))
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [SemanticProfile.meet, SemanticProfile.join] <;>
    first | omega | exact le_sup_inf

/-- Most restrictive semantic profile. `Nat` fields are 0;
    `WithTop ℕ` fields are `↑0 = some 0` (finite zero, most restrictive). -/
def SemanticProfile.bottom : SemanticProfile where
  length := 0; sqlLength := 0; column := 0
  exprDepth := (0 : ℕ); compoundSelect := (0 : ℕ); vdbeOp := (0 : ℕ)
  functionArg := 0; attached := 0; likePatternLength := 0
  variableNumber := 0; triggerDepth := (0 : ℕ); workerThreads := 0
  hard := ⟨0⟩

instance : Bot SemanticProfile where bot := SemanticProfile.bottom

theorem SemanticProfile.coe_zero_le (x : WithTop ℕ) : (0 : ℕ) ≤ x :=
  WithTop.coe_le_iff.mpr (fun _ h => by subst h; exact Nat.zero_le _)

instance : OrderBot SemanticProfile where
  bot_le a := show a.Relaxes SemanticProfile.bottom from
    ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
     SemanticProfile.coe_zero_le _, SemanticProfile.coe_zero_le _,
     SemanticProfile.coe_zero_le _,
     Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
     Nat.zero_le _, SemanticProfile.coe_zero_le _,
     Nat.zero_le _, Nat.zero_le _⟩

-- ============================================================
-- § 3c  Fieldwise Simp Lemmas (SemanticProfile)
-- ============================================================

@[simp] theorem SemanticProfile.inf_exprDepth (a b : SemanticProfile) : (a ⊓ b).exprDepth = min a.exprDepth b.exprDepth := rfl
@[simp] theorem SemanticProfile.sup_exprDepth (a b : SemanticProfile) : (a ⊔ b).exprDepth = max a.exprDepth b.exprDepth := rfl
@[simp] theorem SemanticProfile.inf_compoundSelect (a b : SemanticProfile) : (a ⊓ b).compoundSelect = min a.compoundSelect b.compoundSelect := rfl
@[simp] theorem SemanticProfile.sup_compoundSelect (a b : SemanticProfile) : (a ⊔ b).compoundSelect = max a.compoundSelect b.compoundSelect := rfl
@[simp] theorem SemanticProfile.inf_vdbeOp (a b : SemanticProfile) : (a ⊓ b).vdbeOp = min a.vdbeOp b.vdbeOp := rfl
@[simp] theorem SemanticProfile.sup_vdbeOp (a b : SemanticProfile) : (a ⊔ b).vdbeOp = max a.vdbeOp b.vdbeOp := rfl
@[simp] theorem SemanticProfile.inf_triggerDepth (a b : SemanticProfile) : (a ⊓ b).triggerDepth = min a.triggerDepth b.triggerDepth := rfl
@[simp] theorem SemanticProfile.sup_triggerDepth (a b : SemanticProfile) : (a ⊔ b).triggerDepth = max a.triggerDepth b.triggerDepth := rfl
@[simp] theorem SemanticProfile.inf_column (a b : SemanticProfile) : (a ⊓ b).column = min a.column b.column := rfl
@[simp] theorem SemanticProfile.sup_column (a b : SemanticProfile) : (a ⊔ b).column = max a.column b.column := rfl
@[simp] theorem SemanticProfile.bottom_exprDepth : SemanticProfile.bottom.exprDepth = ↑(0 : ℕ) := rfl
@[simp] theorem SemanticProfile.bottom_column : SemanticProfile.bottom.column = 0 := rfl

-- ============================================================
-- § 3d  Conversion: Raw ↔ Semantic
-- ============================================================

/-- Lift raw `LimitProfile` to semantic. Zero-disabled fields are
    compile-time-encoded: `0 ↦ ⊤`, `n+1 ↦ ↑(n+1)`. -/
def LimitProfile.toSemantic (p : LimitProfile) : SemanticProfile where
  length := p.length
  sqlLength := p.sqlLength
  column := p.column
  exprDepth := compileEncode p.exprDepth
  compoundSelect := compileEncode p.compoundSelect
  vdbeOp := compileEncode p.vdbeOp
  functionArg := p.functionArg
  attached := p.attached
  likePatternLength := p.likePatternLength
  variableNumber := p.variableNumber
  triggerDepth := compileEncode p.triggerDepth
  workerThreads := p.workerThreads
  hard := p.hard

/-- Project semantic profile back to raw. `⊤ ↦ 0`, `↑n ↦ n`. -/
def SemanticProfile.toRaw (s : SemanticProfile) : LimitProfile where
  length := s.length
  sqlLength := s.sqlLength
  column := s.column
  exprDepth := compileDecode s.exprDepth
  compoundSelect := compileDecode s.compoundSelect
  vdbeOp := compileDecode s.vdbeOp
  functionArg := s.functionArg
  attached := s.attached
  likePatternLength := s.likePatternLength
  variableNumber := s.variableNumber
  triggerDepth := compileDecode s.triggerDepth
  workerThreads := s.workerThreads
  hard := s.hard

/-- Raw → semantic → raw is the identity. -/
theorem SemanticProfile.toRaw_toSemantic (p : LimitProfile) :
    p.toSemantic.toRaw = p := by
  simp [LimitProfile.toSemantic, SemanticProfile.toRaw,
        compileDecode_encode]

-- ============================================================
-- § 3e  WithTop Lattice Examples
-- ============================================================

section SemanticExamples

/-- `x ⊓ ⊤ = x` for depth: meet with "no limit" = the original limit. -/
example (x : WithTop ℕ) : x ⊓ ⊤ = x := by simp
example (x : WithTop ℕ) : ⊤ ⊓ x = x := by simp

/-- `x ⊔ ⊤ = ⊤` for depth: join with "no limit" = "no limit". -/
example (x : WithTop ℕ) : x ⊔ ⊤ = ⊤ := by simp
example (x : WithTop ℕ) : ⊤ ⊔ x = ⊤ := by simp

/-- ↑n ≤ ⊤: every finite limit is below "no limit". -/
example (n : ℕ) : (↑n : WithTop ℕ) ≤ ⊤ := le_top

/-- ⊥ of SemanticProfile has finite-zero depth, not ⊤. -/
example : SemanticProfile.bottom.exprDepth = ↑(0 : ℕ) := rfl
example : SemanticProfile.bottom.exprDepth ≠ (⊤ : WithTop ℕ) := by
  simp [SemanticProfile.bottom]

/-- Meet on SemanticProfile is below each argument. -/
example (a b : SemanticProfile) : a.Relaxes (a.meet b) :=
  ⟨min_le_left .., min_le_left .., min_le_left ..,
   min_le_left .., min_le_left .., min_le_left ..,
   min_le_left .., min_le_left .., min_le_left ..,
   min_le_left .., min_le_left .., min_le_left ..,
   min_le_left ..⟩

/-- Join on SemanticProfile is above each argument. -/
example (a b : SemanticProfile) : (a.join b).Relaxes a :=
  ⟨le_max_left .., le_max_left .., le_max_left ..,
   le_max_left .., le_max_left .., le_max_left ..,
   le_max_left .., le_max_left .., le_max_left ..,
   le_max_left .., le_max_left .., le_max_left ..,
   le_max_left ..⟩

/-- Bot of SemanticProfile is below everything. -/
example (a : SemanticProfile) : a.Relaxes SemanticProfile.bottom :=
  ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
   SemanticProfile.coe_zero_le _, SemanticProfile.coe_zero_le _,
   SemanticProfile.coe_zero_le _,
   Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
   Nat.zero_le _, SemanticProfile.coe_zero_le _,
   Nat.zero_le _, Nat.zero_le _⟩

/-- Default profile has finite depth (exprDepth = 1000). -/
example : LimitProfile.default.toSemantic.exprDepth = ↑(1000 : ℕ) := by
  simp [LimitProfile.toSemantic, compileEncode, LimitProfile.default]

/-- A compile-time-disabled profile has ⊤ depth. -/
example : ({ exprDepth := 0 } : LimitProfile).toSemantic.exprDepth = ⊤ := by
  simp [LimitProfile.toSemantic, compileEncode]

/-- Finite depth in the semantic profile stays finite after roundtrip. -/
example (n : ℕ) (hn : 0 < n) :
    ({ exprDepth := n } : LimitProfile).toSemantic.exprDepth = ↑n := by
  simp [LimitProfile.toSemantic, compileEncode]
  omega

end SemanticExamples

-- ============================================================
-- § 3f  Compile-Time Image Characterization
-- ============================================================

/-- A `WithTop ℕ` value is in the image of `compileEncode` iff it is
    `⊤` (disabled) or `↑n` with `n > 0` (positive finite limit).

    `↑0` (finite zero) is a valid **runtime** limit — it means "most
    restrictive" in a build where checking is compiled — but it is NOT
    producible by compile-time encoding, since `compileEncode 0 = ⊤`.

    This characterizes the representable effective values for compile-time
    profiles. After a runtime override via `sqlite3_limit()`, the value
    can be any `↑n` including `↑0`. -/
def IsCompileImage (v : WithTop ℕ) : Prop :=
  v = ⊤ ∨ ∃ n : ℕ, 0 < n ∧ v = ↑n

instance (v : WithTop ℕ) : Decidable (IsCompileImage v) := by
  unfold IsCompileImage
  cases v with
  | top => exact .isTrue (Or.inl rfl)
  | coe n =>
    cases n with
    | zero =>
      apply Decidable.isFalse
      rintro (h | ⟨m, hm, h⟩)
      · exact WithTop.coe_ne_top h
      · exact absurd (WithTop.coe_injective h) (by omega)
    | succ k =>
      exact .isTrue (Or.inr ⟨k+1, Nat.succ_pos k, rfl⟩)

/-- Every compile-time value encodes to a representable effective value. -/
theorem isCompileImage_encode (n : ℕ) : IsCompileImage (compileEncode n) := by
  cases n with
  | zero => exact Or.inl (by simp [compileEncode])
  | succ k => exact Or.inr ⟨k+1, Nat.succ_pos k, by simp [compileEncode]⟩

/-- Finite zero is NOT in the compile-time image. -/
theorem not_isCompileImage_coe_zero :
    ¬ IsCompileImage (↑(0 : ℕ) : WithTop ℕ) := by
  rintro (h | ⟨n, hn, h⟩)
  · exact WithTop.coe_ne_top h
  · exact absurd (WithTop.coe_injective h) (by omega)

/-- `encode ∘ decode = id` exactly on the compile-time image. -/
theorem compileEncode_decode_eq_iff (v : WithTop ℕ) :
    compileEncode (compileDecode v) = v ↔ IsCompileImage v := by
  constructor
  · intro h; cases v with
    | top => exact Or.inl rfl
    | coe n => cases n with
      | zero => simp [compileDecode, compileEncode] at h
      | succ k => exact Or.inr ⟨k+1, Nat.succ_pos k, rfl⟩
  · intro h; rcases h with rfl | ⟨n, hn, rfl⟩
    · exact compileEncode_decode_top
    · exact compileEncode_decode_pos hn

/-- `toSemantic` produces compile-image values for all zero-disabled fields. -/
theorem LimitProfile.toSemantic_exprDepth_compileImage (p : LimitProfile) :
    IsCompileImage p.toSemantic.exprDepth :=
  isCompileImage_encode p.exprDepth

-- ============================================================
-- § 3g  Semantic Bound Checking
-- ============================================================

/-- Check one `Option Nat` metric against a `WithTop ℕ` semantic bound.
    * `⊤` bound (no limit) → always passes
    * `none` metric (not applicable) → always passes
    * `some n` vs `↑b` → `n ≤ b`

    This is the semantic counterpart of `checkEffective`; both functions
    agree on values in the compile-time image (`compileEncode` output).
    For `↑0` (runtime-only), `checkSemanticBound (some 1) (↑0) = false`:
    a runtime limit of 0 rejects expressions of depth > 0. This differs
    from `checkEffective`'s treatment of compile-time 0 (via
    `effectiveBound .zeroDisables 0 = none` → passes everything).

    **Do not equate these two checks.** `checkSemanticBound` works on
    any `WithTop ℕ` value (compile-time or runtime). `checkEffective`
    with `effectiveBound` is only correct for compile-time sentinel
    values where 0 means "disabled". -/
def checkSemanticBound (metric : Option Nat) (bound : WithTop ℕ) : Bool :=
  match metric, bound with
  | _, none => true       -- ⊤ = no limit
  | none, _ => true       -- metric not applicable
  | some n, some b => n ≤ b

-- ============================================================
-- § 3h  Expression-Depth Effective Assignment and sqlite3_limit Seam
-- ============================================================

/-- Assign an already-clamped effective expression depth to a semantic
    profile. The caller asserts that `val` is the post-capping value
    **and** that checking is compiled in (`SQLITE_MAX_EXPR_DEPTH > 0`).

    `val = 0` produces `↑0` (most restrictive), NOT `⊤` (disabled).
    This is the semantic meaning in a build where `sqlite3ExprCheckHeight`
    exists: `if(nHeight > mxHeight)` with no runtime zero guard.

    This function does NOT model the `sqlite3_limit()` API call itself —
    it does not cap at the hard limit or handle query mode. Use
    `exprDepthLimitRequest` for the full API model.

    Specific to `exprDepth`; other zero-disabled fields are not
    generalized without per-field source verification.

    Ref: SQLite 3.51.0 `src/expr.c` `sqlite3ExprCheckHeight`:
         `#if SQLITE_MAX_EXPR_DEPTH>0` → `if(nHeight>mxHeight)` -/
def SemanticProfile.applyClampedExprDepth (s : SemanticProfile) (val : ℕ) :
    SemanticProfile :=
  { s with exprDepth := ↑val }

/-- Applying clamped depth 0 produces `↑0` (NOT in compile image). -/
theorem SemanticProfile.applyClampedExprDepth_zero_not_compileImage
    (s : SemanticProfile) :
    ¬ IsCompileImage (s.applyClampedExprDepth 0).exprDepth :=
  not_isCompileImage_coe_zero

/-- Applying clamped depth `n+1` IS in the compile-time image. -/
theorem SemanticProfile.applyClampedExprDepth_pos_compileImage
    (s : SemanticProfile) (n : ℕ) :
    IsCompileImage (s.applyClampedExprDepth (n+1)).exprDepth :=
  Or.inr ⟨n+1, Nat.succ_pos n, rfl⟩

/-- Clamped depth assignment is monotone: larger → more permissive. -/
theorem SemanticProfile.applyClampedExprDepth_mono {s : SemanticProfile}
    {a b : ℕ} (h : a ≤ b) :
    (s.applyClampedExprDepth b).Relaxes (s.applyClampedExprDepth a) := by
  refine ⟨le_refl _, le_refl _, le_refl _, ?_, le_refl _, le_refl _,
    le_refl _, le_refl _, le_refl _, le_refl _, le_refl _, le_refl _, le_refl _⟩
  show (↑a : WithTop ℕ) ≤ ↑b
  exact WithTop.coe_le_iff.mpr (fun c hc => by norm_cast at hc; omega)

/-- Model `sqlite3_limit(db, SQLITE_LIMIT_EXPR_DEPTH, newLimit)` for its
    effect on the semantic expression-depth bound.

    Parameters:
    * `compileMax`: the `SQLITE_MAX_EXPR_DEPTH` compile-time value.
      This is `aHardLimit[SQLITE_LIMIT_EXPR_DEPTH]` in `src/main.c`.
      `compileMax = 0` means checking is disabled at compile time.
    * `s`: current semantic profile.
    * `request`: the `newLimit` argument to `sqlite3_limit()`.
      `none` models a negative value (query, no state change).
      `some v` models a nonnegative value (set, capped at `compileMax`).

    Returns the updated semantic profile.

    Behavior per SQLite 3.51.0 `src/main.c` `sqlite3_limit`:

    1. **Query** (`request = none`): no state change. The C API returns
       the prior `db->aLimit[id]` value, but this model does not return
       it — it is a raw encoding and would require `compileDecode` to
       interpret, which conflates runtime-set-zero with compile-disabled.
       See `exprDepthLimitPriorRaw` for the raw return value.

    2. **Set** (`request = some v`): caps `v` at the positive compile-time
       maximum: `db->aLimit[id] = min v compileMax`. The effective depth
       becomes `↑(min v compileMax)`.

    3. **Disabled build** (`compileMax = 0`): effective value stays `⊤`
       regardless. The `sqlite3ExprCheckHeight` function is not compiled
       (`#if SQLITE_MAX_EXPR_DEPTH>0`), so the `aLimit[]` slot exists
       but is never read by any enforcement code. `sqlite3_limit()` still
       updates it, but the semantic effect is nil.

    **Return value caveat:** `sqlite3_limit()` returns the *prior* raw
    `db->aLimit[id]`, NOT the effective semantic value. In a disabled
    build, the return is `0` but the effective value is `⊤`. After
    `sqlite3_limit(db, .., 0)` in an enabled build, the return is the
    *previous* raw value, and the new effective value is `↑0`.

    Specific to `exprDepth`; not generalized to other zero-disabled fields.

    Ref: SQLite 3.51.0 `src/main.c`:
         `oldLimit = db->aLimit[limitId];`
         `if(newLimit>=0){ if(newLimit>aHardLimit[limitId]) newLimit=aHardLimit[limitId]; db->aLimit[limitId]=newLimit; }`
         `return oldLimit;` -/
def exprDepthLimitRequest (compileMax : ℕ) (s : SemanticProfile)
    (request : Option ℕ) : SemanticProfile :=
  if compileMax = 0 then
    -- Disabled build: effective value stays ⊤ regardless of request.
    -- The raw aLimit[] slot is updated but never read.
    s
  else match request with
    | none => s                -- Query: no state change
    | some v =>
      -- Set: cap at compile-time max, then apply
      s.applyClampedExprDepth (min v compileMax)

-- **Return value note:** `sqlite3_limit()` returns the *prior* raw
-- `db->aLimit[id]`, not the effective semantic value. That prior raw
-- value is `compileDecode s.exprDepth` in the current encoding. The
-- caller must NOT re-interpret it through `compileEncode` — that
-- conflates runtime-set-zero with compile-time-disabled. We document
-- this but do not model the return as a separate function.

/-- Disabled build: `sqlite3_limit` has no effect on effective depth. -/
theorem exprDepthLimitRequest_disabled (s : SemanticProfile) (req : Option ℕ) :
    exprDepthLimitRequest 0 s req = s := by
  simp [exprDepthLimitRequest]

/-- Query mode: no state change regardless of compile-time max. -/
theorem exprDepthLimitRequest_query (compileMax : ℕ) (s : SemanticProfile) :
    exprDepthLimitRequest compileMax s none = s := by
  unfold exprDepthLimitRequest
  split <;> rfl

/-- Set mode in enabled build: effective depth = ↑(min v compileMax). -/
theorem exprDepthLimitRequest_set {compileMax v : ℕ} (hc : 0 < compileMax)
    (s : SemanticProfile) :
    (exprDepthLimitRequest compileMax s (some v)).exprDepth
    = ↑(min v compileMax) := by
  simp only [exprDepthLimitRequest, show compileMax ≠ 0 from by omega, ite_false,
    SemanticProfile.applyClampedExprDepth]

/-- Set mode caps at compile-time max: cannot exceed `compileMax`. -/
theorem exprDepthLimitRequest_le_compileMax {compileMax v : ℕ}
    (hc : 0 < compileMax) (s : SemanticProfile) :
    (exprDepthLimitRequest compileMax s (some v)).exprDepth
    ≤ ↑compileMax := by
  rw [exprDepthLimitRequest_set hc]
  exact WithTop.coe_le_iff.mpr (fun c hc' => by norm_cast at hc'; omega)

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
-- § 6b  BoundedConfig Order (raw, no Lattice registration)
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

-- ---- Raw meet/join examples ----

/-- Raw meet is a lower bound. -/
example (a b : LimitProfile) : a.meet b ≤ a := LimitProfile.meet_le_left a b

/-- Raw join is an upper bound. -/
example (a b : LimitProfile) : a ≤ a.join b := LimitProfile.le_max_left a b

/-- LE and Relaxes correspond. -/
example (a b : LimitProfile) (h : a ≤ b) : b.Relaxes a := h
example (a b : LimitProfile) (h : b.Relaxes a) : a ≤ b := h

/-- Fieldwise simp: meet projections reduce to Nat.min. -/
example (a b : LimitProfile) (h : a.column ≤ 100) : (a.meet b).column ≤ 100 := by simp; omega

/-- Security meet default = security (security is rawly below default). -/
example : (LimitProfile.security3461.meet .default) = .security3461 := by
  have h := LimitProfile.security_le_default
  apply LimitProfile.le_antisymm (LimitProfile.meet_le_left ..)
  exact LimitProfile.le_meet (le_refl _) h

/-- BoundedConfig meet preserves the tighter profile. -/
example : (BoundedConfig.meet .security3461 .default).config
    = LimitProfile.security3461 := by
  simp only [BoundedConfig.meet]
  have h := LimitProfile.security_le_default
  apply LimitProfile.le_antisymm (LimitProfile.meet_le_left ..)
  exact LimitProfile.le_meet (le_refl _) h

end Examples

end Silmaril.SQLite.Limits
