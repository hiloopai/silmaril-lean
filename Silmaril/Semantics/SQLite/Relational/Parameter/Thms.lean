module

public import Silmaril.Semantics.SQLite.Relational.Parameter.Defs

/-! # Host Parameters: Theorems

Properties of the parameter resolution algorithm and binding operations.
Short proofs (about three lines) stay here; longer proofs would go to
`Silmaril/Proofs/Semantics/SQLite/Relational/Parameter/`.

## Resolution properties

- **Monotonicity**: `resolve` never decreases `nextIndex`.
- **Round trip**: `sqliteIndexToFin` and `finToSqliteIndex` are inverses.

## Binding properties

- **Bind identity**: binding at slot `i` and reading slot `i` returns the value.
- **Bind separation**: binding at slot `i` does not change slot `j ≠ i`.
- **Close totality**: closing an all-unbound binding yields the default everywhere.
- **Range checking**: `bindAt` succeeds for valid indices, fails otherwise. -/

@[expose] public section

namespace Silmaril.SQLite.Relational.Parameter

-- ═══════════════════════════════════════════════════════════════════════════
-- § Resolution monotonicity
-- ═══════════════════════════════════════════════════════════════════════════

/-- `resolve` never decreases `nextIndex`. -/
theorem resolve_nextIndex_le (state : ResolutionState) (token : SurfaceToken) :
    state.nextIndex ≤ (state.resolve token).1.nextIndex := by
  cases token with
  | anonymous => exact Nat.le_add_right _ _
  | numbered n raw => exact Nat.le_max_left _ _
  | named p sfx =>
    simp only [ResolutionState.resolve]
    match state.nameMap.lookup (p.char.toString ++ sfx) with
    | some _ => exact Nat.le_refl _
    | none => exact Nat.le_add_right _ _

-- ═══════════════════════════════════════════════════════════════════════════
-- § Index round trips
-- ═══════════════════════════════════════════════════════════════════════════

/-- Converting a `Fin n` to a 1-based SQLite index and back recovers the
original index. -/
theorem sqliteIndexToFin_finToSqliteIndex {n : Nat} (i : Fin n) :
    sqliteIndexToFin n (finToSqliteIndex i) = some i := by
  unfold sqliteIndexToFin finToSqliteIndex
  split
  · exact congrArg some (Fin.ext (by simp))
  · next hn => exact absurd (And.intro (by omega : 0 < i.val + 1) (by omega : i.val + 1 ≤ n)) hn

/-- `finToSqliteIndex` always produces a valid 1-based index. -/
theorem finToSqliteIndex_pos {n : Nat} (i : Fin n) :
    0 < finToSqliteIndex i := by
  unfold finToSqliteIndex; omega

/-- `finToSqliteIndex` is at most `n`. -/
theorem finToSqliteIndex_le {n : Nat} (i : Fin n) :
    finToSqliteIndex i ≤ n := by
  unfold finToSqliteIndex; omega

-- ═══════════════════════════════════════════════════════════════════════════
-- § Binding properties
-- ═══════════════════════════════════════════════════════════════════════════

/-- Binding at slot `i` and reading slot `i` returns the bound value. -/
theorem bind_read_self {n : Nat} {Value : Type}
    (binding : PartialBinding n Value) (i : Fin n) (v : Value) :
    (binding.bind i v).value i = some v := by
  simp [PartialBinding.bind]

/-- Binding at slot `i` does not change slot `j ≠ i`. -/
theorem bind_read_other {n : Nat} {Value : Type}
    (binding : PartialBinding n Value) (i j : Fin n) (v : Value) (h : j ≠ i) :
    (binding.bind i v).value j = binding.value j := by
  simp [PartialBinding.bind, h]

/-- Unbinding slot `i` and reading slot `i` returns `none`. -/
theorem unbind_read_self {n : Nat} {Value : Type}
    (binding : PartialBinding n Value) (i : Fin n) :
    (binding.unbind i).value i = none := by
  simp [PartialBinding.unbind]

-- Helper lemmas for sqliteIndexToFin used in bindAt proofs.

private theorem sqliteIndexToFin_some {n sqlIdx : Nat}
    (hpos : 0 < sqlIdx) (hle : sqlIdx ≤ n) :
    ∃ i, sqliteIndexToFin n sqlIdx = some i := by
  unfold sqliteIndexToFin; split
  · exact ⟨_, rfl⟩
  · next hn => exact absurd (And.intro hpos hle) hn

private theorem sqliteIndexToFin_none_zero {n : Nat} :
    sqliteIndexToFin n 0 = none := by
  unfold sqliteIndexToFin; split
  · next hc => exact absurd hc.1 (by omega)
  · rfl

private theorem sqliteIndexToFin_none_overflow {n sqlIdx : Nat} (h : n < sqlIdx) :
    sqliteIndexToFin n sqlIdx = none := by
  unfold sqliteIndexToFin; split
  · next hc => exact absurd hc.2 (by omega)
  · rfl

/-- `bindAt` with a valid 1-based index succeeds. -/
theorem bindAt_valid {n : Nat} {Value : Type}
    (binding : PartialBinding n Value) (sqlIdx : Nat) (v : Value)
    (hpos : 0 < sqlIdx) (hle : sqlIdx ≤ n) :
    ∃ b, binding.bindAt sqlIdx v = .ok b := by
  obtain ⟨i, hi⟩ := sqliteIndexToFin_some hpos hle
  exact ⟨_, by unfold PartialBinding.bindAt; rw [hi]⟩

/-- `bindAt` with index 0 fails (SQLite indices are 1-based). -/
theorem bindAt_range_zero {n : Nat} {Value : Type}
    (binding : PartialBinding n Value) (v : Value) :
    binding.bindAt 0 v = .error .range := by
  unfold PartialBinding.bindAt; rw [sqliteIndexToFin_none_zero]

/-- `bindAt` with an index > n fails. -/
theorem bindAt_range_overflow {n : Nat} {Value : Type}
    (binding : PartialBinding n Value) (sqlIdx : Nat) (v : Value)
    (h : n < sqlIdx) :
    binding.bindAt sqlIdx v = .error .range := by
  unfold PartialBinding.bindAt; rw [sqliteIndexToFin_none_overflow h]

/-- Mapping over a total binding preserves every slot. -/
theorem TotalBinding.map_value {n : Nat} {A B : Type} (f : A → B)
    (binding : TotalBinding n A) (i : Fin n) :
    (binding.map f).value i = f (binding.value i) := by
  simp [TotalBinding.map]

/-- Closing an all-unbound partial binding yields the default at every slot. -/
theorem close_unbound {n : Nat} {Value : Type} (nullValue : Value) (i : Fin n) :
    ((PartialBinding.unbound n Value).close nullValue).value i = nullValue := by
  simp [PartialBinding.close, PartialBinding.unbound]

-- ═══════════════════════════════════════════════════════════════════════════
-- § ParamLit properties
-- ═══════════════════════════════════════════════════════════════════════════

/-- Interpreting a scalar literal ignores the binding. -/
theorem ParamLit.interp_scalar {Scalar V : Type} {n : Nat}
    (interpScalar : Scalar → V) (binding : TotalBinding n V) (v : Scalar) :
    (ParamLit.scalar v).interp interpScalar binding = interpScalar v := by
  rfl

/-- Interpreting a param literal reads the binding at that slot. -/
theorem ParamLit.interp_param {Scalar V : Type} {n : Nat}
    (interpScalar : Scalar → V) (binding : TotalBinding n V) (i : Fin n) :
    (ParamLit.param i).interp interpScalar binding = binding.value i := by
  rfl

/-- `mapParam id` is the identity on `ParamLit`. -/
theorem ParamLit.mapParam_id {Scalar : Type} {n : Nat}
    (l : ParamLit Scalar n) :
    l.mapParam id = l := by
  cases l <;> rfl

/-- `mapScalar id` is the identity on `ParamLit`. -/
theorem ParamLit.mapScalar_id {Scalar : Type} {n : Nat}
    (l : ParamLit Scalar n) :
    l.mapScalar id = l := by
  cases l <;> rfl

/-- `toScalar` is a left inverse of `ofScalar` at `n = 0`. -/
theorem ParamLit.toScalar_ofScalar {Scalar : Type} (v : Scalar) :
    (ParamLit.ofScalar (n := 0) v).toScalar = v := by
  rfl

-- ═══════════════════════════════════════════════════════════════════════════
-- § Bind adapter properties
-- ═══════════════════════════════════════════════════════════════════════════

/-- `toEnv` extracts the same function as the total binding's `.value`. -/
theorem TotalBinding.toEnv_eq_value {n : Nat} {Value : Type}
    (binding : TotalBinding n Value) :
    binding.toEnv = binding.value := by
  rfl

/-- Closing a partial binding and extracting `toEnv` agrees with
directly extracting `toEnv` with the same null value. -/
theorem PartialBinding.toEnv_eq_close_value {n : Nat} {Value : Type}
    (binding : PartialBinding n Value) (nullValue : Value) :
    binding.toEnv nullValue = (binding.close nullValue).value := by
  rfl

/-- Building a total binding via `bind` then extracting `toEnv` reads the
bound value at the bound slot. -/
theorem TotalBinding.toEnv_bind {n : Nat} {Value : Type}
    (binding : PartialBinding n Value) (i : Fin n) (v : Value)
    (nullValue : Value) :
    (binding.bind i v).toEnv nullValue i = v := by
  simp [PartialBinding.toEnv, PartialBinding.close, PartialBinding.bind]

/-- The `envForResolved` adapter looks up by slot index, ignoring the name. -/
theorem TotalBinding.envForResolved_eq {n : Nat} {Value Name : Type}
    (binding : TotalBinding n Value) (rp : ResolvedParam n Name) :
    binding.envForResolved rp = binding.value rp.index := by
  rfl

end Silmaril.SQLite.Relational.Parameter
