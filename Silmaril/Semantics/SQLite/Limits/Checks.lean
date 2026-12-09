module

import Silmaril.Semantics.SQLite.Limits.Thms
import Silmaril.Semantics.SQLite.Limits.Adapter.HostParam.Defs
import Silmaril.Semantics.SQLite.Limits.Config.Thms

/-!
# Build checks for the SQLite Limits module

The machine adapter has its own checks in
`Silmaril.Machine.SQLite.Limits.Adapter.Compile.Checks`.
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

-- Meet/join lattice properties (backward-compatible aliases)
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
  intro ⟨_, _, h, _⟩; simp [SourceBounds.sqlite3461] at h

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

-- variableNumber is zeroIsLiteral, so raw adapter suffices
-- for effective semantics too (host-param effective = raw)
example : LimitId.variableNumber.zeroPolicy = .zeroIsLiteral := rfl

-- ---- LimitProfile: PartialOrder + Min/Max ----

-- Typeclass instances resolve
#check (inferInstance : PartialOrder LimitProfile)

-- Meet/join as min/max
example (a b : LimitProfile) : min a b ≤ a := LimitProfile.meet_le_left a b
example (a b : LimitProfile) : min a b ≤ b := LimitProfile.meet_le_right a b
example (a b : LimitProfile) : a ≤ max a b := LimitProfile.le_max_left a b
example (a b : LimitProfile) : b ≤ max a b := LimitProfile.le_max_right a b

-- Fieldwise simp on meet/join
example (a b : LimitProfile) : (a.meet b).column = min a.column b.column := by simp [LimitProfile.meet]
example (a b : LimitProfile) : (a.join b).exprDepth = max a.exprDepth b.exprDepth := by simp [LimitProfile.join]
example : LimitProfile.zero.column = 0 := by simp [LimitProfile.zero]

-- Fieldwise simp closes arithmetic goals
example (a b : LimitProfile) (h : a.column ≤ 100) : (a.meet b).column ≤ 100 := by
  simp [LimitProfile.meet]; omega

-- Relaxes ↔ ≤ interop
example (a b : LimitProfile) (h : a ≤ b) : b.Relaxes a := h
example (a b : LimitProfile) (h : b.Relaxes a) : a ≤ b := h

-- ---- Security Profile ----

-- Security profile exists and projects correctly
example : LimitProfile.security3461.length = 1000000 := rfl
example : LimitProfile.security3461.sqlLength = 100000 := rfl
example : LimitProfile.security3461.column = 100 := rfl
example : LimitProfile.security3461.exprDepth = 10 := rfl
example : LimitProfile.security3461.compoundSelect = 3 := rfl
example : LimitProfile.security3461.vdbeOp = 25000 := rfl
example : LimitProfile.security3461.functionArg = 8 := rfl
example : LimitProfile.security3461.attached = 0 := rfl
example : LimitProfile.security3461.likePatternLength = 50 := rfl
example : LimitProfile.security3461.variableNumber = 10 := rfl
example : LimitProfile.security3461.triggerDepth = 10 := rfl

-- workerThreads not overridden → inherits default (0)
example : LimitProfile.security3461.workerThreads = 0 := rfl

-- joinTableCap is hard, not adjustable → inherits (64)
example : LimitProfile.security3461.hard.joinTableCap = 64 := rfl

-- Security ≤ default and source-admissible
example : LimitProfile.security3461 ≤ LimitProfile.default :=
  LimitProfile.security_le_default
example : LimitProfile.security3461.SourceAdmissible .sqlite3461 :=
  LimitProfile.security_sourceAdmissible
example : LimitProfile.security3461.SourceAdmissible .sqlite3510 :=
  LimitProfile.security_sourceAdmissible_3510

-- Security as BoundedConfig
#check BoundedConfig.security3461

-- Security meet with default = security (security is below default)
example : LimitProfile.security3461.meet .default = .security3461 := by
  decide

-- 0-disabled security fields are positive: no ambiguity
example : 0 < LimitProfile.security3461.exprDepth := by decide
example : 0 < LimitProfile.security3461.compoundSelect := by decide

-- ---- BoundedConfig PartialOrder ----

-- Typeclass instances resolve on BoundedConfig
#check (inferInstance : PartialOrder (BoundedConfig .sqlite3461))

-- Meet and join preserve source-admissibility
example (a b : BoundedConfig .sqlite3461) : BoundedConfig .sqlite3461 :=
  a.meet b
example (a b : BoundedConfig .sqlite3461) : BoundedConfig .sqlite3461 :=
  a.join b

-- ---- SemanticProfile: Full Mathlib Lattice ----

-- Typeclass instances resolve
#check (inferInstance : PartialOrder SemanticProfile)
#check (inferInstance : Lattice SemanticProfile)
#check (inferInstance : DistribLattice SemanticProfile)
#check (inferInstance : OrderBot SemanticProfile)

-- ⊓/⊔/⊥ notation works
example (a b : SemanticProfile) : a.Relaxes (a.meet b) :=
  ⟨min_le_left .., min_le_left .., min_le_left ..,
   min_le_left .., min_le_left .., min_le_left ..,
   min_le_left .., min_le_left .., min_le_left ..,
   min_le_left .., min_le_left .., min_le_left ..,
   min_le_left ..⟩

-- WithTop ℕ depth: x ⊓ ⊤ = x, x ⊔ ⊤ = ⊤
example (x : WithTop ℕ) : x ⊓ ⊤ = x := by simp
example (x : WithTop ℕ) : x ⊔ ⊤ = ⊤ := by simp

-- toSemantic/toRaw roundtrip
example (p : LimitProfile) : p.toSemantic.toRaw = p :=
  SemanticProfile.toRaw_toSemantic p

-- Compile-time encoding
example : compileEncode 0 = ⊤ := by simp [compileEncode]
example : compileEncode 1000 = ↑(1000 : ℕ) := by simp [compileEncode]
example (n : ℕ) : compileDecode (compileEncode n) = n :=
  compileDecode_encode n

-- Default profile depth
example : LimitProfile.default.toSemantic.exprDepth = ↑(1000 : ℕ) := by
  simp [LimitProfile.toSemantic, compileEncode, LimitProfile.default]

-- Disabled depth → ⊤
example : ({ exprDepth := 0 } : LimitProfile).toSemantic.exprDepth = ⊤ := by
  simp [LimitProfile.toSemantic, compileEncode]

-- ---- IsCompileImage characterization ----

-- Encode produces compile image
example (n : ℕ) : IsCompileImage (compileEncode n) :=
  isCompileImage_encode n

-- ⊤ is in the compile image
example : IsCompileImage (⊤ : WithTop ℕ) := Or.inl rfl

-- Positive finite is in the compile image
example : IsCompileImage (↑(42 : ℕ) : WithTop ℕ) :=
  Or.inr ⟨42, by omega, rfl⟩

-- ↑0 is NOT in the compile image (runtime-only state)
example : ¬ IsCompileImage (↑(0 : ℕ) : WithTop ℕ) :=
  not_isCompileImage_coe_zero

-- Roundtrip iff compile image
example (v : WithTop ℕ) :
    compileEncode (compileDecode v) = v ↔ IsCompileImage v :=
  compileEncode_decode_eq_iff v

-- ---- checkSemanticBound ----

-- ⊤ bound passes everything
example : checkSemanticBound (some 999999) (⊤ : WithTop ℕ) = true := rfl

-- None metric passes everything
example : checkSemanticBound none (↑(0 : ℕ) : WithTop ℕ) = true := rfl

-- Finite bound checks normally
example : checkSemanticBound (some 5) (↑(10 : ℕ) : WithTop ℕ) = true := rfl
example : checkSemanticBound (some 11) (↑(10 : ℕ) : WithTop ℕ) = false := rfl

-- ↑0 bound: rejects any positive metric (runtime 0 = most restrictive)
example : checkSemanticBound (some 1) (↑(0 : ℕ) : WithTop ℕ) = false := rfl
example : checkSemanticBound (some 0) (↑(0 : ℕ) : WithTop ℕ) = true := rfl

-- ---- Expression-depth setter seam ----

-- Runtime set to 0 gives finite 0, NOT ⊤
example (s : SemanticProfile) :
    (s.applyClampedExprDepth 0).exprDepth = ↑(0 : ℕ) := rfl
example (s : SemanticProfile) :
    (s.applyClampedExprDepth 0).exprDepth ≠ (⊤ : WithTop ℕ) := by
  simp [SemanticProfile.applyClampedExprDepth]

-- Runtime set to 10 gives finite 10
example (s : SemanticProfile) :
    (s.applyClampedExprDepth 10).exprDepth = ↑(10 : ℕ) := rfl

-- Runtime 0 is NOT compile-time representable
example (s : SemanticProfile) :
    ¬ IsCompileImage (s.applyClampedExprDepth 0).exprDepth :=
  s.applyClampedExprDepth_zero_not_compileImage

-- Runtime positive IS compile-time representable
example (s : SemanticProfile) :
    IsCompileImage (s.applyClampedExprDepth 10).exprDepth :=
  s.applyClampedExprDepth_pos_compileImage 9

-- Setter monotone: 5 relaxes 3
example (s : SemanticProfile) :
    (s.applyClampedExprDepth 5).Relaxes (s.applyClampedExprDepth 3) :=
  SemanticProfile.applyClampedExprDepth_mono (by omega)

-- ---- SemanticWithinLimits ----

-- Typeclass instance resolves
#check (inferInstance : Decidable (SemanticWithinLimits FragmentMetrics.empty
    LimitProfile.default.toSemantic))

-- Empty fragment always passes
example (s : SemanticProfile) : SemanticWithinLimits FragmentMetrics.empty s :=
  SemanticWithinLimits.empty s

-- Monotonicity: wider profile accepts more
example (m : FragmentMetrics) (t s : SemanticProfile)
    (h : SemanticWithinLimits m t) (rel : s.Relaxes t) :
    SemanticWithinLimits m s :=
  h.mono rel

-- Equivalence with EffectiveWithinLimits on compile-time profiles
example (m : FragmentMetrics) (p : LimitProfile) :
    SemanticWithinLimits m p.toSemantic ↔ EffectiveWithinLimits m p :=
  semanticWithinLimits_iff_effective m p

-- Default profile equivalence chain:
-- WithinLimits ↔ EffectiveWithinLimits ↔ SemanticWithinLimits
example (m : FragmentMetrics) :
    SemanticWithinLimits m LimitProfile.default.toSemantic ↔
    WithinLimits m .default := by
  rw [semanticWithinLimits_iff_effective]
  exact effectiveWithinLimits_iff_default m

-- Runtime-modified profile: depth 0 rejects expr height > 0
example : ¬ SemanticWithinLimits
    { FragmentMetrics.empty with exprHeight := some 1 }
    (LimitProfile.default.toSemantic.applyClampedExprDepth 0) := by
  intro ⟨h, _⟩
  simp [checkSemanticBound, SemanticProfile.applyClampedExprDepth] at h

-- Runtime-modified profile: depth 10 accepts expr height ≤ 10
example : SemanticWithinLimits
    { FragmentMetrics.empty with exprHeight := some 10 }
    (LimitProfile.default.toSemantic.applyClampedExprDepth 10) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  simp [checkSemanticBound, checkMetric, SemanticProfile.applyClampedExprDepth,
    LimitProfile.toSemantic, compileEncode, LimitProfile.default,
    FragmentMetrics.empty]

-- Literal limits remain finite when their raw value is zero.
example : LimitId.vdbeOp.zeroPolicy = .zeroIsLiteral := rfl
example : LimitId.triggerDepth.zeroPolicy = .zeroIsLiteral := rfl

-- Any request in a correctly initialized disabled build keeps unlimited depth.
example (req : Option ℕ) :
    (exprDepthLimitRequest 0 ({ exprDepth := 0 } : LimitProfile).toSemantic req).exprDepth = ⊤ :=
  exprDepthLimitRequest_valid (exprDepthValid_initial ({ exprDepth := 0 } : LimitProfile)) req

-- Setting zero in an enabled build rejects positive heights.
example : checkSemanticBound (some 1)
    (exprDepthLimitRequest 1000 LimitProfile.default.toSemantic (some 0)).exprDepth = false := rfl

-- ---- exprDepthLimitRequest (sqlite3_limit API model) ----

-- Disabled build: no effect regardless of request
example (s : SemanticProfile) :
    exprDepthLimitRequest 0 s (some 500) = s :=
  exprDepthLimitRequest_disabled s (some 500)

example (s : SemanticProfile) :
    exprDepthLimitRequest 0 s none = s :=
  exprDepthLimitRequest_disabled s none

-- Query mode: no state change
example (s : SemanticProfile) :
    exprDepthLimitRequest 1000 s none = s :=
  exprDepthLimitRequest_query 1000 s

-- Set mode: effective = ↑(min v compileMax)
-- Request below compile max: uses request
example (s : SemanticProfile) :
    (exprDepthLimitRequest 1000 s (some 500)).exprDepth = ↑(500 : ℕ) := by
  simp [exprDepthLimitRequest_set (by omega : 0 < 1000)]

-- Request above compile max: capped at compile max
example (s : SemanticProfile) :
    (exprDepthLimitRequest 1000 s (some 2000)).exprDepth = ↑(1000 : ℕ) := by
  simp [exprDepthLimitRequest_set (by omega : 0 < 1000)]

-- Request of 0 in enabled build: ↑0, most restrictive (NOT disabled)
example (s : SemanticProfile) :
    (exprDepthLimitRequest 1000 s (some 0)).exprDepth = ↑(0 : ℕ) := by
  simp [exprDepthLimitRequest_set (by omega : 0 < 1000)]

-- Cap proof: effective never exceeds compile max
example (s : SemanticProfile) (v : ℕ) :
    (exprDepthLimitRequest 1000 s (some v)).exprDepth ≤ ↑(1000 : ℕ) :=
  exprDepthLimitRequest_le_compileMax (by omega) s

-- Prior raw return is NOT the effective value:
-- In disabled build, raw return is 0 but effective is ⊤
example : compileDecode (⊤ : WithTop ℕ) = 0 := rfl
-- After set-to-0 in enabled build, effective is ↑0 (most restrictive)
-- but the return value would be the PRIOR raw value (not modeled here)

end ConfigChecks

namespace Silmaril.SQLite.Limits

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
   Nat.zero_le _,
   Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
   Nat.zero_le _, Nat.zero_le _,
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

end Silmaril.SQLite.Limits

namespace Silmaril.SQLite.Limits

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
