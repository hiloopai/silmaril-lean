module

public import Silmaril.Semantics.SQLite.Limits.Config.Defs
public import Silmaril.Semantics.SQLite.Limits.Thms
import Silmaril.Proofs.Semantics.SQLite.Limits.Config.Bounds

/-!
# Effective Semantics and WithinLimits Connection

Connects the raw `WithinLimits` predicate (which checks `m.field ≤ p.bound`)
to the effective semantics of compile-time profiles where 0-disabled fields impose no limit.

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

`EffectiveWithinLimits` interprets expression depth as the build
maximum. Use `SemanticWithinLimits` on the updated profile after an
expression-depth request. The raw depth alone loses build information.

## Semantic acceptance

`SemanticWithinLimits` is the **primary acceptance predicate** for
semantic profiles. It uses `WithTop ℕ` ≤ directly and is monotone in
`SemanticProfile.Relaxes` without qualifications. For compile-time
profiles, it is equivalent to `EffectiveWithinLimits` via `toSemantic`.

## Reference

* `src/expr.c` `sqlite3ExprCheckHeight`: `#if SQLITE_MAX_EXPR_DEPTH>0`
  (compile-time guard), then `if(nHeight>mxHeight)` — no runtime zero guard
* `src/parse.y` checks compound terms when the runtime bound is positive.
-/

@[expose] public section

namespace Silmaril.SQLite.Limits

/-! ## Raw → Effective (conservative direction) -/

/-- Raw `WithinLimits` implies `EffectiveWithinLimits`: the raw predicate
    is strictly more conservative (rejects more queries). -/
theorem WithinLimits.toEffective {m : FragmentMetrics} {p : LimitProfile}
    (h : WithinLimits m p) : EffectiveWithinLimits m p :=
  Proofs.WithinLimits.toEffective h

/-! ## Effective → Raw (when bounds are positive) -/

/-- When all 0-disabled AST-checked bounds are positive, `EffectiveWithinLimits`
    and `WithinLimits` are equivalent.

    The two AST-checked 0-disabled fields are `exprDepth` and `compoundSelect`.
    When both are `> 0`, their effective bounds equal their raw values, so the
    predicates coincide. -/
theorem effectiveWithinLimits_iff_of_pos {m : FragmentMetrics} {p : LimitProfile}
    (h_expr : 0 < p.exprDepth) (h_comp : 0 < p.compoundSelect) :
    EffectiveWithinLimits m p ↔ WithinLimits m p :=
  Proofs.effectiveWithinLimits_iff_of_pos h_expr h_comp

/-! ## Effective Monotonicity -/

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
    EffectiveWithinLimits m wider :=
  Proofs.EffectiveWithinLimits.mono h h_expr h_comp h_func h_join h_var h_col

/-! ## Relaxes implies Effective Relaxes (when both positive) -/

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

/-! ## Empty fragment -/

/-- The empty fragment satisfies `EffectiveWithinLimits` for any profile. -/
theorem EffectiveWithinLimits.empty (p : LimitProfile) :
    EffectiveWithinLimits FragmentMetrics.empty p := by
  simp only [EffectiveWithinLimits, FragmentMetrics.empty,
    checkMetric, checkEffective, effectiveBound]
  cases p.exprDepth <;> cases p.compoundSelect <;> simp

/-! ## Default profile connection -/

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

/-! ## Semantic WithinLimits: Monotonicity -/

/-- `SemanticWithinLimits` is monotone in the semantic order: if
    `s` relaxes `t` and metrics satisfy `t`, they satisfy `s`.

    This is the key advantage of the semantic representation: monotonicity
    holds unconditionally, without the `effectiveFieldRelaxes` qualifications
    needed for `EffectiveWithinLimits`. -/
theorem SemanticWithinLimits.mono {m : FragmentMetrics} {t s : SemanticProfile}
    (h : SemanticWithinLimits m t) (rel : s.Relaxes t) :
    SemanticWithinLimits m s :=
  Proofs.SemanticWithinLimits.mono h rel

/-! ## Semantic WithinLimits: Empty Fragment -/

/-- The empty fragment satisfies `SemanticWithinLimits` for any profile. -/
theorem SemanticWithinLimits.empty (s : SemanticProfile) :
    SemanticWithinLimits FragmentMetrics.empty s := by
  simp only [SemanticWithinLimits, FragmentMetrics.empty,
    checkMetric, checkSemanticBound]
  cases s.exprDepth <;> cases s.compoundSelect <;> simp

/-! ## Equivalence with EffectiveWithinLimits on Compile Profiles -/

/-- For compile-time profiles, `SemanticWithinLimits` on the semantic
    representation is equivalent to `EffectiveWithinLimits` on the raw
    representation.

    This bridges the two predicates: use `EffectiveWithinLimits` with raw
    `LimitProfile` values (compile-time defaults), and `SemanticWithinLimits`
    with `SemanticProfile` (after runtime overrides or lattice operations).

    **Scope:** this equivalence holds only for profiles produced by
    `toSemantic` (compile-time interpretation). After a runtime override
    produces `↑0` for a zero-disabled field, `SemanticWithinLimits`
    correctly rejects metrics exceeding 0, while `EffectiveWithinLimits`
    with raw 0 would incorrectly treat it as disabled. -/
theorem semanticWithinLimits_iff_effective (m : FragmentMetrics)
    (p : LimitProfile) :
    SemanticWithinLimits m p.toSemantic ↔ EffectiveWithinLimits m p :=
  Proofs.semanticWithinLimits_iff_effective m p

/-- Repeated queries and updates preserve the bound for the same build. -/
theorem exprDepthLimitRequest_valid {compileMax : ℕ} {s : SemanticProfile}
    (h : ExprDepthValid compileMax s) (req : Option ℕ) :
    ExprDepthValid compileMax (exprDepthLimitRequest compileMax s req) :=
  Proofs.exprDepthLimitRequest_valid h req

/-- `encode ∘ decode = id` exactly on the compile-time image. -/
theorem compileEncode_decode_eq_iff (v : WithTop ℕ) :
    compileEncode (compileDecode v) = v ↔ IsCompileImage v :=
  Proofs.compileEncode_decode_eq_iff v

/-- Source-admissibility is preserved by meet (componentwise min).

    Proof sketch per constraint type:
    * Upper bounds: `min(a.f, b.f) ≤ a.f ≤ max`, by transitivity.
    * Lower bounds: `min ≤ a.f` and `min ≤ b.f`, so `min ≤ min(a.f, b.f)`.
    * Cross-field (`sqlLength ≤ length`): `a.sql ≤ a.len` and
      `b.sql ≤ b.len` imply `min(a.sql, b.sql) ≤ min(a.len, b.len)`. -/
theorem SourceAdmissible_meet {sb : SourceBounds} {a b : LimitProfile}
    (ha : a.SourceAdmissible sb) (hb : b.SourceAdmissible sb) :
    (min a b).SourceAdmissible sb :=
  Proofs.SourceAdmissible_meet ha hb

/-- Source-admissibility is preserved by join (componentwise max). -/
theorem SourceAdmissible_join {sb : SourceBounds} {a b : LimitProfile}
    (ha : a.SourceAdmissible sb) (hb : b.SourceAdmissible sb) :
    (max a b).SourceAdmissible sb :=
  Proofs.SourceAdmissible_join ha hb

/-- Meet of two bounded configs. -/
def BoundedConfig.meet {sb : SourceBounds}
    (a b : BoundedConfig sb) : BoundedConfig sb :=
  ⟨min a.config b.config, SourceAdmissible_meet a.admissible b.admissible⟩

/-- Join of two bounded configs. -/
def BoundedConfig.join {sb : SourceBounds}
    (a b : BoundedConfig sb) : BoundedConfig sb :=
  ⟨max a.config b.config, SourceAdmissible_join a.admissible b.admissible⟩

end Silmaril.SQLite.Limits
