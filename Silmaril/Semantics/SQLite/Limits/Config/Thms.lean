module

public import Silmaril.Semantics.SQLite.Limits.Config.Defs
public import Silmaril.Semantics.SQLite.Limits.Thms

/-!
# Effective Semantics and WithinLimits Connection

Connects the raw `WithinLimits` predicate (which checks `m.field ≤ p.bound`)
to the effective runtime semantics where 0-disabled fields impose no limit.

## Key results

* `EffectiveWithinLimits`: like `WithinLimits` but uses `effectiveBound` for
  the two AST-checked 0-disabled fields (`exprDepth`, `compoundSelect`).
* `WithinLimits → EffectiveWithinLimits`: raw is strictly more conservative.
* `EffectiveWithinLimits ↔ WithinLimits` when `exprDepth > 0` and
  `compoundSelect > 0`: the two agree when no field is in its "disabled" state.
* `EffectiveWithinLimits.mono`: monotone under effective relaxation, which
  correctly handles the 0-disabled reversal.

## Why two predicates

`WithinLimits` is the **safe conservative** check: it rejects queries that
*might* exceed a limit if the field were set to its literal value. This is
correct for contract checking where limits are always positive.

`EffectiveWithinLimits` is the **accurate runtime** check: it matches what
SQLite 3.46.1 actually enforces, including the `>0` guards that skip
enforcement for zero-valued limits.

For fields with `zeroPolicy = .zeroIsLiteral` (column, functionArg, attached,
likePatternLength, variableNumber, workerThreads, length, sqlLength), the
effective and raw semantics are identical.

## c33eb46a coordination

The host-parameter adapter (`Adapter/HostParam/Defs.lean`) checks
`maxHostParamIndex` against `variableNumber`, which has `zeroIsLiteral`
policy. The effective and raw bounds coincide for this field, so the
existing `fromMaxSlot_within` theorem works for both predicates.

## Reference

* `src/expr.c` `exprCheckHeight`: `if(pParse->nHeight>db->aLimit[..] && db->aLimit[..]>0)`
* `src/select.c`: compound select enforcement with `>0` guard
-/

@[expose] public section

namespace Silmaril.SQLite.Limits

-- ============================================================
-- § 1  Effective WithinLimits
-- ============================================================

/-- `EffectiveWithinLimits m p` holds when every applicable metric in `m`
    is within the **effective** limit of profile `p`, accounting for
    0-disabled fields.

    For `exprDepth` and `compoundSelect` (the two AST-checked fields with
    `zeroPolicy = .zeroDisables`), a raw value of 0 means "no limit"
    (the check is skipped). For all other AST-checked fields, the
    effective and raw bounds are identical. -/
def EffectiveWithinLimits (m : FragmentMetrics) (p : LimitProfile) : Prop :=
  checkEffective m.exprHeight (effectiveBound .zeroDisables p.exprDepth) = true ∧
  checkEffective m.compoundSelectTerms (effectiveBound .zeroDisables p.compoundSelect) = true ∧
  checkMetric m.maxFunctionArity p.functionArg = true ∧
  checkMetric m.joinSources p.hard.joinTableCap = true ∧
  checkMetric m.maxHostParamIndex p.variableNumber = true ∧
  checkMetric m.projectionWidth p.column = true ∧
  checkMetric m.groupByCount p.column = true ∧
  checkMetric m.orderByCount p.column = true ∧
  checkMetric m.insertValueCount p.column = true ∧
  checkMetric m.updateSetCount p.column = true

instance (m : FragmentMetrics) (p : LimitProfile) : Decidable (EffectiveWithinLimits m p) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

-- ============================================================
-- § 2  Raw → Effective (conservative direction)
-- ============================================================

/-- A raw `checkMetric` pass implies `checkEffective` pass for the
    same field under any zero policy. -/
private theorem checkMetric_to_checkEffective {m : Option Nat} {bound : Nat}
    {pol : ZeroPolicy}
    (h : checkMetric m bound = true) :
    checkEffective m (effectiveBound pol bound) = true := by
  cases m with
  | none =>
    cases pol <;> cases bound <;> simp [checkEffective, effectiveBound]
  | some n =>
    simp [checkMetric] at h
    cases pol with
    | zeroIsLiteral => simp [effectiveBound, checkEffective]; exact h
    | zeroDisables =>
      cases bound with
      | zero => simp [effectiveBound, checkEffective]
      | succ k => simp [effectiveBound, checkEffective]; exact h

/-- Raw `WithinLimits` implies `EffectiveWithinLimits`: the raw predicate
    is strictly more conservative (rejects more queries). -/
theorem WithinLimits.toEffective {m : FragmentMetrics} {p : LimitProfile}
    (h : WithinLimits m p) : EffectiveWithinLimits m p := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  exact ⟨checkMetric_to_checkEffective h1,
         checkMetric_to_checkEffective h2,
         h3, h4, h5, h6, h7, h8, h9, h10⟩

-- ============================================================
-- § 3  Effective → Raw (when bounds are positive)
-- ============================================================

/-- When `bound > 0`, `checkEffective m (effectiveBound .zeroDisables bound)`
    reduces to `checkMetric m bound`. -/
private theorem checkEffective_to_checkMetric {m : Option Nat} {bound : Nat}
    (hpos : 0 < bound)
    (h : checkEffective m (effectiveBound .zeroDisables bound) = true) :
    checkMetric m bound = true := by
  cases m with
  | none => simp [checkMetric]
  | some n =>
    cases bound with
    | zero => omega
    | succ k =>
      simp [effectiveBound, checkEffective] at h
      simp [checkMetric]
      exact h

/-- When all 0-disabled AST-checked bounds are positive, `EffectiveWithinLimits`
    and `WithinLimits` are equivalent.

    The two AST-checked 0-disabled fields are `exprDepth` and `compoundSelect`.
    When both are `> 0`, their effective bounds equal their raw values, so the
    predicates coincide. -/
theorem effectiveWithinLimits_iff_of_pos {m : FragmentMetrics} {p : LimitProfile}
    (h_expr : 0 < p.exprDepth) (h_comp : 0 < p.compoundSelect) :
    EffectiveWithinLimits m p ↔ WithinLimits m p := by
  constructor
  · intro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    exact ⟨checkEffective_to_checkMetric h_expr h1,
           checkEffective_to_checkMetric h_comp h2,
           h3, h4, h5, h6, h7, h8, h9, h10⟩
  · exact WithinLimits.toEffective

-- ============================================================
-- § 4  Effective Monotonicity
-- ============================================================

/-- Per-field effective relaxation for a 0-disabled bound.
    `0` is top (most permissive), so "wider relaxes stricter" means:
    * if stricter is unlimited (0), wider must also be unlimited (0)
    * if stricter has a bound (> 0), wider is either unlimited (0) or ≥ -/
def effectiveFieldRelaxes (wider_val stricter_val : Nat) : Prop :=
  (stricter_val = 0 → wider_val = 0) ∧
  (0 < stricter_val → stricter_val ≤ wider_val ∨ wider_val = 0)

instance (w s : Nat) : Decidable (effectiveFieldRelaxes w s) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Monotonicity for a single metric against an effectively-relaxed
    0-disabled bound. -/
private theorem effectiveField_checkEffective_mono
    {m : Option Nat} {wider_val stricter_val : Nat}
    (hrel : effectiveFieldRelaxes wider_val stricter_val)
    (h : checkEffective m (effectiveBound .zeroDisables stricter_val) = true) :
    checkEffective m (effectiveBound .zeroDisables wider_val) = true := by
  obtain ⟨h_zero, h_pos⟩ := hrel
  cases m with
  | none =>
    cases wider_val <;> simp [effectiveBound, checkEffective]
  | some n =>
    cases stricter_val with
    | zero =>
      -- stricter = 0 (unlimited) → wider must be 0 (unlimited)
      have := h_zero rfl; subst this
      simp [effectiveBound, checkEffective]
    | succ k =>
      -- stricter > 0
      simp [effectiveBound, checkEffective] at h
      have hp := h_pos (by omega)
      cases hp with
      | inl hle =>
        cases wider_val with
        | zero => simp [effectiveBound, checkEffective]
        | succ j =>
          simp [effectiveBound, checkEffective]; omega
      | inr hw0 =>
        subst hw0; simp [effectiveBound, checkEffective]

/-- Monotonicity for `checkMetric` under plain `≤`. -/
private theorem checkMetric_mono' {m : Option Nat} {a b : Nat}
    (hab : a ≤ b) (h : checkMetric m a = true) : checkMetric m b = true := by
  cases m with
  | none => simp [checkMetric]
  | some n => simp [checkMetric] at h ⊢; exact Nat.le_trans h hab

/-- `EffectiveWithinLimits` is monotone under effective relaxation:
    if metrics satisfy the stricter profile and the wider profile
    effectively relaxes it, the metrics satisfy the wider profile. -/
theorem EffectiveWithinLimits.mono {m : FragmentMetrics}
    {stricter wider : LimitProfile}
    (h : EffectiveWithinLimits m stricter)
    -- The two 0-disabled AST-checked fields
    (h_expr : effectiveFieldRelaxes wider.exprDepth stricter.exprDepth)
    (h_comp : effectiveFieldRelaxes wider.compoundSelect stricter.compoundSelect)
    -- The 8 zeroIsLiteral AST-checked fields (plain ≤)
    (h_func : stricter.functionArg ≤ wider.functionArg)
    (h_join : stricter.hard.joinTableCap ≤ wider.hard.joinTableCap)
    (h_var : stricter.variableNumber ≤ wider.variableNumber)
    (h_col : stricter.column ≤ wider.column) :
    EffectiveWithinLimits m wider := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  exact ⟨effectiveField_checkEffective_mono h_expr h1,
         effectiveField_checkEffective_mono h_comp h2,
         checkMetric_mono' h_func h3,
         checkMetric_mono' h_join h4,
         checkMetric_mono' h_var h5,
         checkMetric_mono' h_col h6,
         checkMetric_mono' h_col h7,
         checkMetric_mono' h_col h8,
         checkMetric_mono' h_col h9,
         checkMetric_mono' h_col h10⟩

-- ============================================================
-- § 5  Relaxes implies Effective Relaxes (when both positive)
-- ============================================================

/-- Raw `≤` implies effective field relaxation when the stricter bound
    is positive: if `0 < s` and `s ≤ w`, then `w` effectively relaxes `s`. -/
theorem effectiveFieldRelaxes_of_le_pos {wider_val stricter_val : Nat}
    (h : stricter_val ≤ wider_val) (h_pos : 0 < stricter_val) :
    effectiveFieldRelaxes wider_val stricter_val :=
  ⟨fun h0 => by omega, fun _ => Or.inl h⟩

/-- Under raw `Relaxes` with positive 0-disabled bounds,
    `EffectiveWithinLimits` is monotone in the same direction. -/
theorem EffectiveWithinLimits.mono_of_relaxes_pos {m : FragmentMetrics}
    {stricter wider : LimitProfile}
    (h : EffectiveWithinLimits m stricter)
    (rel : wider.Relaxes stricter)
    (h_expr : 0 < stricter.exprDepth)
    (h_comp : 0 < stricter.compoundSelect) :
    EffectiveWithinLimits m wider :=
  EffectiveWithinLimits.mono h
    (effectiveFieldRelaxes_of_le_pos rel.exprDepth h_expr)
    (effectiveFieldRelaxes_of_le_pos rel.compoundSelect h_comp)
    rel.functionArg rel.joinTableCap rel.variableNumber rel.column

-- ============================================================
-- § 6  Empty fragment
-- ============================================================

/-- The empty fragment satisfies `EffectiveWithinLimits` for any profile. -/
theorem EffectiveWithinLimits.empty (p : LimitProfile) :
    EffectiveWithinLimits FragmentMetrics.empty p := by
  simp only [EffectiveWithinLimits, FragmentMetrics.empty,
    checkMetric, checkEffective, effectiveBound]
  cases p.exprDepth <;> cases p.compoundSelect <;> simp

-- ============================================================
-- § 7  Default profile connection
-- ============================================================

/-- The default profile has positive 0-disabled AST bounds, so raw and
    effective predicates agree. -/
theorem default_pos_exprDepth : 0 < LimitProfile.default.exprDepth := by decide
theorem default_pos_compoundSelect : 0 < LimitProfile.default.compoundSelect := by decide

/-- For the default profile, `WithinLimits` and `EffectiveWithinLimits`
    are equivalent. This justifies using the simpler raw predicate when
    working with standard (non-customized) limits. -/
theorem effectiveWithinLimits_iff_default (m : FragmentMetrics) :
    EffectiveWithinLimits m .default ↔ WithinLimits m .default :=
  effectiveWithinLimits_iff_of_pos default_pos_exprDepth default_pos_compoundSelect

end Silmaril.SQLite.Limits
