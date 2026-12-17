module

public import Silmaril.Semantics.Relational.ParseCompose.Defs
public import Silmaril.Semantics.Relational.UB.Thms

/-!
# Parse composition: classification equations and compatibility

Proved (all axiom-free unless noted):

**Success-only classification equations (§ 1):**
Each `ParseOutcome` case maps to a known form in the UB, Explicit and
Catastrophic models. These are `@[simp]` reductions.

**Success-only safety (§ 2):**
An explicit classification is `Safe` exactly when the parse outcome is
not `.ub`. Miss and error both produce safe (defined, empty) models.

**Success-only collapse compatibility (§ 3):**
The explicit classification followed by `collapse` equals the direct
catastrophic classification: `(toExplicit …).collapse = toCatastrophic …`.

**Widen compatibility (§ 4):**
Widening miss to UB is compatible with the explicit model: the widened
model refines the original in the explicit product order.

**Shared-defined agreement (§ 5):**
When two parsers agree on the defined domain (`SharedDefined`), their
explicit queries agree on inputs where both succeed.

**Success-only pre-state preservation (§ 6):**
The canonical stateful composition `composeStateful` satisfies
`StatefulPreservation`: on parse failure, the result set is empty.

**Lifting compatibility (§ 7):**
`ofParserSig` and `ofNarrow` preserve the classification of their source.

**Map preserves classification (§ 8).**

**Error-preserving classification equations (§ 9):**
Each `ParseOutcome` case maps to a known form in the error-preserving
explicit and catastrophic models. These are `@[simp]` reductions.

**Error-preserving safety (§ 10):**
The error-preserving explicit observation is `Safe` for ok, miss, and
error outcomes (error produces `defined {.error e}`, which is safe),
and not safe for UB.

**Error-preserving collapse compatibility (§ 11):**
`(toExplicitPreserving …).collapse = toCatastrophicPreserving …`, at
both the outcome and query levels.

**Error-preserving pre-state preservation (§ 12):**
`composeStatefulPreserving` satisfies `StatefulPreservation`: on parse
failure, any observed error result preserves the pre-state.
-/

@[expose] public section

namespace Silmaril.Relational.ParseCompose

open Silmaril (UB)
open Silmaril.Relational.UB

variable {A B E F : Type}
variable {Result Reason : Type*}

-- ============================================================
-- § 1. Classification equations
-- ============================================================

-- UB classification

@[simp] theorem ParseOutcome.toUB_ok (a : A) :
    (ParseOutcome.ok (E := E) a).toUB = UB.ok (some a) := rfl

@[simp] theorem ParseOutcome.toUB_miss :
    (ParseOutcome.miss (A := A) (E := E)).toUB = UB.ok none := rfl

@[simp] theorem ParseOutcome.toUB_error (e : E) :
    (ParseOutcome.error (A := A) e).toUB = UB.ok none := rfl

@[simp] theorem ParseOutcome.toUB_ub (reason : String) :
    (ParseOutcome.ub (A := A) (E := E) reason).toUB = UB.ub := rfl

-- Explicit classification

@[simp] theorem ParseOutcome.toExplicit_ok (a : A) (eval : A → Set Result)
    (ubReason : String → Reason) :
    (ParseOutcome.ok (E := E) a).toExplicit eval ubReason = Explicit.defined (eval a) := rfl

@[simp] theorem ParseOutcome.toExplicit_miss (eval : A → Set Result)
    (ubReason : String → Reason) :
    (ParseOutcome.miss (A := A) (E := E)).toExplicit eval ubReason = Explicit.defined ∅ := rfl

@[simp] theorem ParseOutcome.toExplicit_error (e : E) (eval : A → Set Result)
    (ubReason : String → Reason) :
    (ParseOutcome.error (A := A) e).toExplicit eval ubReason = Explicit.defined ∅ := rfl

@[simp] theorem ParseOutcome.toExplicit_ub (reason : String) (eval : A → Set Result)
    (ubReason : String → Reason) :
    (ParseOutcome.ub (A := A) (E := E) reason).toExplicit eval ubReason =
      Explicit.undefined (ubReason reason) := rfl

-- Catastrophic classification

@[simp] theorem ParseOutcome.toCatastrophic_ok (a : A) (eval : A → Set Result) :
    (ParseOutcome.ok (E := E) a).toCatastrophic eval = Catastrophic.defined (eval a) := rfl

@[simp] theorem ParseOutcome.toCatastrophic_miss (eval : A → Set Result) :
    (ParseOutcome.miss (A := A) (E := E)).toCatastrophic eval = Catastrophic.defined ∅ := rfl

@[simp] theorem ParseOutcome.toCatastrophic_error (e : E) (eval : A → Set Result) :
    (ParseOutcome.error (A := A) e).toCatastrophic eval = Catastrophic.defined ∅ := rfl

@[simp] theorem ParseOutcome.toCatastrophic_ub (reason : String) (eval : A → Set Result) :
    (ParseOutcome.ub (A := A) (E := E) reason).toCatastrophic eval = ⊤ := rfl

-- ============================================================
-- § 2. Safety
-- ============================================================

theorem ParseOutcome.toExplicit_safe_of_ok (a : A) (eval : A → Set Result)
    (ubReason : String → Reason) :
    ((ParseOutcome.ok (E := E) a).toExplicit eval ubReason).Safe :=
  Explicit.safe_defined _

theorem ParseOutcome.toExplicit_safe_of_miss (eval : A → Set Result)
    (ubReason : String → Reason) :
    ((ParseOutcome.miss (A := A) (E := E)).toExplicit eval ubReason).Safe :=
  Explicit.safe_defined _

theorem ParseOutcome.toExplicit_safe_of_error (e : E) (eval : A → Set Result)
    (ubReason : String → Reason) :
    ((ParseOutcome.error (A := A) e).toExplicit eval ubReason).Safe :=
  Explicit.safe_defined _

theorem ParseOutcome.toExplicit_not_safe_of_ub (reason : String) (eval : A → Set Result)
    (ubReason : String → Reason) :
    ¬((ParseOutcome.ub (A := A) (E := E) reason).toExplicit eval ubReason).Safe := by
  simp [ParseOutcome.toExplicit, Explicit.undefined, Explicit.Safe, Explicit.reasons]

-- ============================================================
-- § 3. Collapse compatibility
-- ============================================================

/-- The explicit classification followed by `collapse` equals the direct
catastrophic classification. Both paths into the UB algebra agree. -/
theorem ParseOutcome.toExplicit_collapse_eq_toCatastrophic
    (outcome : ParseOutcome A E) (eval : A → Set Result)
    (ubReason : String → Reason) :
    (outcome.toExplicit eval ubReason).collapse = outcome.toCatastrophic eval := by
  cases outcome <;> simp [ParseOutcome.toExplicit, ParseOutcome.toCatastrophic]

/-- The query-level version: `toExplicitQuery` collapsed equals
`toCatastrophicQuery` pointwise. -/
theorem StmtParser.toExplicitQuery_collapse_eq_toCatastrophicQuery
    {I : Type} {DB : Type*}
    (parser : StmtParser I A E) (eval : DB → A → Set Result)
    (ubReason : String → Reason) :
    (fun db input => (parser.toExplicitQuery eval ubReason db input).collapse) =
      parser.toCatastrophicQuery eval := by
  funext db input
  exact ParseOutcome.toExplicit_collapse_eq_toCatastrophic (parser.parse input) (eval db) ubReason

-- ============================================================
-- § 4. Widen compatibility
-- ============================================================

/-- Widening miss to UB makes the explicit model at least as severe:
the widened model is `≥` in the explicit product order (more UB reasons). -/
theorem ParseOutcome.toExplicit_le_widenMiss
    (outcome : ParseOutcome A E) (eval : A → Set Result)
    (ubReason : String → Reason) :
    outcome.toExplicit eval ubReason ≤ outcome.widenMiss.toExplicit eval ubReason := by
  cases outcome with
  | ok _ | error _ | ub _ => exact le_refl _
  | miss =>
    simp [ParseOutcome.widenMiss, ParseOutcome.toExplicit]
    exact ⟨Set.empty_subset _, Set.empty_subset _⟩

/-- Widening all failures to UB is also monotone in the explicit order. -/
theorem ParseOutcome.toExplicit_le_widenAll
    (outcome : ParseOutcome A E) (eval : A → Set Result)
    (ubReason : String → Reason) :
    outcome.toExplicit eval ubReason ≤ outcome.widenAll.toExplicit eval ubReason := by
  cases outcome with
  | ok _ | ub _ => exact le_refl _
  | miss =>
    simp [ParseOutcome.widenAll, ParseOutcome.toExplicit]
    exact ⟨Set.empty_subset _, Set.empty_subset _⟩
  | error _ =>
    simp [ParseOutcome.widenAll, ParseOutcome.toExplicit]
    exact ⟨Set.empty_subset _, Set.empty_subset _⟩

-- ============================================================
-- § 5. Shared-defined agreement
-- ============================================================

/-- When two parsers agree on the defined domain, their explicit queries
agree at inputs where both succeed. -/
theorem SharedDefined.explicitQuery_agree
    {I : Type} {E₁ E₂ : Type} {DB : Type*}
    {p₁ : StmtParser I A E₁} {p₂ : StmtParser I A E₂}
    (shared : SharedDefined p₁ p₂)
    (eval : DB → A → Set Result) (ubReason : String → Reason)
    {db : DB} {input : I} {a₁ a₂ : A}
    (h₁ : p₁.parse input = .ok a₁) (h₂ : p₂.parse input = .ok a₂) :
    p₁.toExplicitQuery eval ubReason db input =
    p₂.toExplicitQuery eval ubReason db input := by
  have : a₁ = a₂ := shared input a₁ a₂ h₁ h₂
  simp [StmtParser.toExplicitQuery, h₁, h₂, this]

-- ============================================================
-- § 6. Pre-state preservation
-- ============================================================

/-- The canonical stateful composition satisfies pre-state preservation:
when the parser fails, the result set is empty, so no state change can
be observed. -/
theorem statefulPreservation_composeStateful
    {I : Type} {DB : Type*}
    (parser : StmtParser I A E) (eval : StatefulEval DB A Result) :
    StatefulPreservation parser (parser.composeStateful eval) := by
  intro input db hNotOk r db' hMem
  simp [StmtParser.composeStateful] at hMem
  split at hMem
  · rename_i a heq; simp [ParseOutcome.isOk, heq] at hNotOk
  all_goals simp at hMem

-- ============================================================
-- § 7. Lifting compatibility
-- ============================================================

variable {I : Type}

/-- `ofParserSig` preserves the parse outcome: success maps to success. -/
theorem StmtParser.ofParserSig_ok
    (parser : Silmaril.SQLite.Relational.Compiler.ParserSig I A E)
    {input : I} {a : A}
    (h : parser.parse input = .ok a) :
    (StmtParser.ofParserSig parser).parse input = .ok a := by
  simp [StmtParser.ofParserSig, h]

/-- `ofParserSig` preserves the parse outcome: error maps to error. -/
theorem StmtParser.ofParserSig_error
    (parser : Silmaril.SQLite.Relational.Compiler.ParserSig I A E)
    {input : I} {e : E}
    (h : parser.parse input = .error e) :
    (StmtParser.ofParserSig parser).parse input = .error e := by
  simp [StmtParser.ofParserSig, h]

/-- `ofParserSig` never produces UB: `ParserSig` has no UB concept. -/
theorem StmtParser.ofParserSig_no_ub
    (parser : Silmaril.SQLite.Relational.Compiler.ParserSig I A E)
    (input : I) :
    ((StmtParser.ofParserSig parser).parse input).isUB = false := by
  simp [StmtParser.ofParserSig]
  cases parser.parse input <;> simp [ParseOutcome.isUB]

/-- `ofNarrow` maps `some a` to `.ok a`. -/
theorem StmtParser.ofNarrow_some
    (narrow : Silmaril.SQLite.Relational.Compiler.NarrowParserSig I A)
    {input : I} {a : A}
    (h : narrow.parse? input = some a) :
    (StmtParser.ofNarrow narrow).parse input = .ok a := by
  simp [StmtParser.ofNarrow, h]

/-- `ofNarrow` maps `none` to `.ub`. -/
theorem StmtParser.ofNarrow_none
    (narrow : Silmaril.SQLite.Relational.Compiler.NarrowParserSig I A)
    {input : I}
    (h : narrow.parse? input = none) :
    (StmtParser.ofNarrow narrow).parse input = .ub "unspecified" := by
  simp [StmtParser.ofNarrow, h]

-- ============================================================
-- § 8. Map preserves classification
-- ============================================================

theorem ParseOutcome.isOk_map (f : A → B) (o : ParseOutcome A E) :
    (o.map f).isOk = o.isOk := by
  cases o <;> rfl

theorem ParseOutcome.isUB_map (f : A → B) (o : ParseOutcome A E) :
    (o.map f).isUB = o.isUB := by
  cases o <;> rfl

theorem ParseOutcome.isOrdinaryFailure_map (f : A → B) (o : ParseOutcome A E) :
    (o.map f).isOrdinaryFailure = o.isOrdinaryFailure := by
  cases o <;> rfl

-- ============================================================
-- § 9. Error-preserving classification equations
-- ============================================================

-- Explicit (preserving)

@[simp] theorem ParseOutcome.toExplicitPreserving_ok (a : A) (eval : A → Set Result)
    (ubReason : String → Reason) :
    (ParseOutcome.ok (E := E) a).toExplicitPreserving eval ubReason =
      Explicit.defined (Except.ok '' eval a) := rfl

@[simp] theorem ParseOutcome.toExplicitPreserving_miss (eval : A → Set Result)
    (ubReason : String → Reason) :
    (ParseOutcome.miss (A := A) (E := E)).toExplicitPreserving eval ubReason =
      Explicit.defined ∅ := rfl

@[simp] theorem ParseOutcome.toExplicitPreserving_error (e : E) (eval : A → Set Result)
    (ubReason : String → Reason) :
    (ParseOutcome.error (A := A) e).toExplicitPreserving eval ubReason =
      Explicit.defined {Except.error e} := rfl

@[simp] theorem ParseOutcome.toExplicitPreserving_ub (reason : String) (eval : A → Set Result)
    (ubReason : String → Reason) :
    (ParseOutcome.ub (A := A) (E := E) reason).toExplicitPreserving eval ubReason =
      Explicit.undefined (ubReason reason) := rfl

-- Catastrophic (preserving)

@[simp] theorem ParseOutcome.toCatastrophicPreserving_ok (a : A) (eval : A → Set Result) :
    (ParseOutcome.ok (E := E) a).toCatastrophicPreserving eval =
      Catastrophic.defined (Except.ok '' eval a) := rfl

@[simp] theorem ParseOutcome.toCatastrophicPreserving_miss (eval : A → Set Result) :
    (ParseOutcome.miss (A := A) (E := E)).toCatastrophicPreserving eval =
      Catastrophic.defined ∅ := rfl

@[simp] theorem ParseOutcome.toCatastrophicPreserving_error (e : E) (eval : A → Set Result) :
    (ParseOutcome.error (A := A) e).toCatastrophicPreserving eval =
      Catastrophic.defined {Except.error e} := rfl

@[simp] theorem ParseOutcome.toCatastrophicPreserving_ub (reason : String)
    (eval : A → Set Result) :
    (ParseOutcome.ub (A := A) (E := E) reason).toCatastrophicPreserving eval = ⊤ := rfl

-- ============================================================
-- § 10. Error-preserving safety
-- ============================================================

theorem ParseOutcome.toExplicitPreserving_safe_of_ok (a : A) (eval : A → Set Result)
    (ubReason : String → Reason) :
    ((ParseOutcome.ok (E := E) a).toExplicitPreserving eval ubReason).Safe :=
  Explicit.safe_defined _

theorem ParseOutcome.toExplicitPreserving_safe_of_miss (eval : A → Set Result)
    (ubReason : String → Reason) :
    ((ParseOutcome.miss (A := A) (E := E)).toExplicitPreserving eval ubReason).Safe :=
  Explicit.safe_defined _

/-- Parse errors produce a safe (defined) explicit model in the
error-preserving observation. The error is recorded as an ordinary result,
not as a UB reason. -/
theorem ParseOutcome.toExplicitPreserving_safe_of_error (e : E) (eval : A → Set Result)
    (ubReason : String → Reason) :
    ((ParseOutcome.error (A := A) e).toExplicitPreserving eval ubReason).Safe :=
  Explicit.safe_defined _

theorem ParseOutcome.toExplicitPreserving_not_safe_of_ub (reason : String)
    (eval : A → Set Result) (ubReason : String → Reason) :
    ¬((ParseOutcome.ub (A := A) (E := E) reason).toExplicitPreserving eval ubReason).Safe := by
  simp [ParseOutcome.toExplicitPreserving, Explicit.undefined, Explicit.Safe, Explicit.reasons]

-- ============================================================
-- § 11. Error-preserving collapse compatibility
-- ============================================================

/-- The error-preserving explicit observation followed by `collapse` equals
the direct error-preserving catastrophic observation. -/
theorem ParseOutcome.toExplicitPreserving_collapse_eq_toCatastrophicPreserving
    (outcome : ParseOutcome A E) (eval : A → Set Result)
    (ubReason : String → Reason) :
    (outcome.toExplicitPreserving eval ubReason).collapse =
      outcome.toCatastrophicPreserving eval := by
  cases outcome <;> simp [ParseOutcome.toExplicitPreserving, ParseOutcome.toCatastrophicPreserving]

/-- Query-level collapse compatibility for the error-preserving observation. -/
theorem StmtParser.toExplicitQueryPreserving_collapse_eq_toCatastrophicQueryPreserving
    {I : Type} {DB : Type*}
    (parser : StmtParser I A E) (eval : DB → A → Set Result)
    (ubReason : String → Reason) :
    (fun db input => (parser.toExplicitQueryPreserving eval ubReason db input).collapse) =
      parser.toCatastrophicQueryPreserving eval := by
  funext db input
  exact ParseOutcome.toExplicitPreserving_collapse_eq_toCatastrophicPreserving
    (parser.parse input) (eval db) ubReason

-- ============================================================
-- § 12. Error-preserving pre-state preservation
-- ============================================================

/-- The error-preserving stateful composition satisfies pre-state
preservation: on parse error, the error is observed but the state is
unchanged; on miss or UB, the result set is empty. -/
theorem statefulPreservation_composeStatefulPreserving
    {I : Type} {DB : Type*}
    (parser : StmtParser I A E) (eval : StatefulEval DB A Result) :
    StatefulPreservation parser (parser.composeStatefulPreserving eval) := by
  intro input db hNotOk r db' hMem
  simp only [StmtParser.composeStatefulPreserving] at hMem
  split at hMem
  · rename_i a heq; simp [ParseOutcome.isOk, heq] at hNotOk
  · rename_i e heq
    simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hMem
    exact hMem.2
  all_goals simp at hMem

end Silmaril.Relational.ParseCompose
