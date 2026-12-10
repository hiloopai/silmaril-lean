module

/-! # Host Parameters: Surface Tokens, Resolution, Slot Metadata and Bindings

This module is a **semantic model of SQLite's token allocation algorithm**
(`sqlite3ExprAssignVarNumber` in `src/expr.c`), not a parser or lexer.
Surface tokens are inputs from an external tokenizer; this module assigns
slot indices and tracks representative names exactly as SQLite does.

SQLite prepared statements expose parameters through five surface forms:

- `?` — anonymous, automatically assigned the next available index
- `?NNN` — explicitly numbered with a positive 1-based index NNN
- `:VVV` — named with colon prefix
- `@VVV` — named with at-sign prefix
- `$VVV` — named with dollar prefix (admits `::` in Tcl-style names)

**Resolution** assigns each occurrence a 1-based slot index during left-to-right
traversal. The *parameter count* (`sqlite3_bind_parameter_count`) equals the
largest assigned index, not the number of distinct names or textual occurrences.
Gaps are legitimate: `SELECT ?1, ?3` yields a parameter count of 3 with slot 2
unreferenced.

**Representative names.** `sqlite3_bind_parameter_name(stmt, N)` returns the
text of the *first* token that targeted slot N, with these rules:
- Anonymous `?` never registers a representative name.
- Numbered `?NNN` registers its raw text (preserving leading zeros, e.g. `"?01"`)
  as the representative for slot NNN if no earlier token claimed that slot.
- Named `:VVV`/`@VVV`/`$VVV` registers its full text (prefix + suffix) as the
  representative for the assigned slot if no earlier token claimed it.
- Once a slot has a representative, later tokens targeting it do not replace it.

This module separates three concerns:

1. **Surface tokens** — the five lexical forms with full text retained.
   The prefix is part of the name identity: `:x`, `@x` and `$x` are distinct.
2. **Slot metadata** (`Fin n → SlotInfo`) — representative names and
   referenced-vs-gap status per slot, independent of values.
3. **Bindings** (`Fin n → Option Value` or `Fin n → Value`) — per-slot host
   values, partial (SQLite: unbound ↦ NULL) or total (strict analysis).

The AST is polymorphic in a parameter leaf type. Instantiate with:

- `Empty` — parameter-free SQL (also: `Fin 0` for the indexed family)
- `SurfaceToken` — pre-resolution surface syntax
- `Fin n` — resolved bare indices
- `ResolvedParam n Name` — resolved indices with optional abstract name metadata
- `ResolvedParam n String` — resolved indices with optional SQLite string names

Bindings model typed host parameter passing through `sqlite3_bind_*`, not SQL
textual substitution. The two modes are distinguished by `BindingMode`.

**Scope.** This module owns host-parameter representations and
resolution/binding metadata. It does not own substitution proofs or categories,
the expression AST, or a SQLite tokenizer/parser. It models the token
allocation semantics of SQLite 3.54.1 (`src/expr.c`).

**Coordinate.** The parameter count `n` is bounded by
`SQLITE_LIMIT_VARIABLE_NUMBER`; limit checking is owned by
`Silmaril.SQLite.Limits` (#9822, owner 0e73747a), which provides
`LimitProfile.variableNumber` (default 32766 for SQLite ≥ 3.32) and
`Adapter.HostParam.fromMaxSlot`. Parameter footprints (`Fin n → Bool`) compose
with expression scopes (coordinate with the AST owner d3260f81). The
`ResolvedParam` leaf and `PartialBinding`/`TotalBinding` types are designed to
plug into the canonical AST and SELECT types when those are available.

### Preconditions (trusted token allocator)

This module is a token allocator, not a parser/lexer. Callers must supply
well-formed `SurfaceToken` values (`SurfaceToken.WellFormed`):

- Numbered indices must be positive (`?0` is rejected by SQLite).
- `rawText` on numbered tokens must be the original token text (e.g. `"?01"`);
  consistency between `index` and `rawText` is the token producer's
  responsibility.  For programmatic construction, `"?" ++ toString index` is
  the canonical spelling.
- Named suffixes must be nonempty.
- This module does **not** enforce `SQLITE_MAX_VARIABLE_NUMBER` — that is
  the limits module's job (#9822).

**Repository SQLite version.** The repository pins SQLite 3.54.1
(`SQLITE_VERSION_NUMBER = 3054001`). -/

@[expose] public section

namespace Silmaril.SQLite.Relational.Parameter

-- ═══════════════════════════════════════════════════════════════════════════
-- § Surface Syntax
-- ═══════════════════════════════════════════════════════════════════════════

/-- The prefix character on a named parameter token. The prefix is part of
the name identity: `:x`, `@x` and `$x` are three distinct parameters.
SQLite inherits the `$` form from Tcl; `$`-prefixed names admit `::` in
the suffix. -/
inductive Prefix where
  /-- `:VVV` — named with colon. -/
  | colon
  /-- `@VVV` — named with at-sign. -/
  | at
  /-- `$VVV` — named with dollar (Tcl-style, suffix admits `::`). -/
  | dollar
  deriving DecidableEq, Repr

/-- The ASCII prefix character. -/
def Prefix.char : Prefix → Char
  | .colon  => ':'
  | .at     => '@'
  | .dollar => '$'

/-- A parameter token as produced by an external tokenizer, before slot
assignment by the resolution algorithm.

`rawText` on numbered tokens preserves the original spelling including
leading zeros (e.g. `"?01"` vs `"?1"`). SQLite uses this text as the
representative name for the slot when no named token has targeted it.

Well-formedness (`WellFormed`) requires: numbered indices are positive,
numbered raw text is nonempty, named suffixes are nonempty. These are
separated as a predicate rather than embedded as proof fields so that
`SurfaceToken` admits `DecidableEq` and `Repr` without special instances.

**Consistency.** `rawText` must be the original token text for the
numbered parameter. The model trusts the token producer for this; it
does not reparse `rawText`. For programmatic construction, use
`"?" ++ toString index` as the canonical spelling. -/
inductive SurfaceToken where
  /-- `?` — anonymous, assigned the next available 1-based index. -/
  | anonymous
  /-- `?NNN` — explicitly numbered. `rawText` is the full token text
  including `?`, preserving leading zeros (e.g. `"?01"`).
  Well-formed when `index > 0` and `rawText ≠ ""`. -/
  | numbered (index : Nat) (rawText : String)
  /-- `:VVV`, `@VVV` or `$VVV`. Well-formed when `suffix ≠ ""`. -/
  | named (pfx : Prefix) (suffix : String)
  deriving DecidableEq, Repr

/-- Well-formedness for a surface token: numbered indices are positive
(`?0` is not valid SQLite), numbered raw text is nonempty, and named
suffixes are nonempty.

The model trusts the token producer for consistency between `index` and
`rawText` on numbered tokens. -/
def SurfaceToken.WellFormed : SurfaceToken → Prop
  | .anonymous        => True
  | .numbered idx raw => 0 < idx ∧ raw ≠ ""
  | .named _ sfx      => sfx ≠ ""

instance (token : SurfaceToken) : Decidable token.WellFormed := by
  cases token <;> unfold SurfaceToken.WellFormed <;> infer_instance

/-- The full parameter name text, as `sqlite3_bind_parameter_name` would
return for a slot whose first targeting token was this one.

- Anonymous `?` → `none` (never contributes a representative name).
- Numbered `?NNN` → `some rawText` (the full token text, e.g. `"?01"`).
- Named → `some (prefix ++ suffix)` (e.g. `":foo"`, `"@bar"`). -/
def SurfaceToken.fullName : SurfaceToken → Option String
  | .anonymous      => none
  | .numbered _ raw => some raw
  | .named p sfx    => some (p.char.toString ++ sfx)

/-- Convenience: construct a numbered token with canonical spelling. -/
def SurfaceToken.numberedCanonical (index : Nat) : SurfaceToken :=
  .numbered index ("?" ++ toString index)

-- ═══════════════════════════════════════════════════════════════════════════
-- § Resolved Parameter Leaf
-- ═══════════════════════════════════════════════════════════════════════════

/-- A resolved parameter occurrence in an expression, carrying a 0-based
`Fin n` index (representing the 1-based SQLite slot `index.val + 1`) and
optional name metadata. The slot index is the runtime identity; the name
is informational metadata, not a replacement for the index.

Instantiate `Name` with:

- `Empty` — no name metadata (the `name` field is forced to `none`)
- `String` — the full SQLite parameter name (`:foo`, `@bar`, `?1`, `?01`)
- An abstract `Name` type for generic analysis -/
structure ResolvedParam (n : Nat) (Name : Type) where
  /-- 0-based slot index. The corresponding SQLite 1-based index is
  `index.val + 1`. -/
  index : Fin n
  /-- Optional representative name from `sqlite3_bind_parameter_name`.
  `none` for slots reached only by anonymous `?` tokens; slots reached
  by numbered `?NNN` or named tokens carry the first targeting token's
  text (e.g. `"?01"`, `":foo"`). -/
  name : Option Name := none
  deriving Repr

/-- Project to the bare slot index, discarding name metadata. -/
def ResolvedParam.toFin {n : Nat} {Name : Type} (p : ResolvedParam n Name) : Fin n :=
  p.index

/-- Lift a bare `Fin n` index to a `ResolvedParam` with no name metadata. -/
def ResolvedParam.ofFin {n : Nat} (Name : Type) (i : Fin n) : ResolvedParam n Name :=
  ⟨i, none⟩

/-- Change the name type while preserving the slot index. -/
def ResolvedParam.mapName {n : Nat} {A B : Type} (f : A → B)
    (p : ResolvedParam n A) : ResolvedParam n B :=
  ⟨p.index, p.name.map f⟩

/-- Erase name metadata, keeping only the slot index. -/
def ResolvedParam.forgetName {n : Nat} {Name : Type}
    (p : ResolvedParam n Name) : ResolvedParam n Empty :=
  ⟨p.index, none⟩

-- ═══════════════════════════════════════════════════════════════════════════
-- § Slot Metadata
-- ═══════════════════════════════════════════════════════════════════════════

/-- Metadata about a single parameter slot in a prepared statement.

`representativeName` is the full text returned by
`sqlite3_bind_parameter_name` for this slot: the text of the *first*
token (numbered or named) that targeted this index during left-to-right
resolution. `none` only for slots reached exclusively by anonymous `?`
tokens, or for unreferenced gap slots.

`referenced` distinguishes active slots (at least one surface token resolved
to this index) from gaps (the index exists because a higher index was
assigned, but no token targets this slot). Both kinds accept `sqlite3_bind_*`
calls; the distinction is for static analysis. -/
structure SlotInfo where
  /-- The representative name, as `sqlite3_bind_parameter_name` returns.
  `none` for anonymous-only or unreferenced gap slots. -/
  representativeName : Option String := none
  /-- `true` if at least one surface token resolved to this slot;
  `false` for gap slots (e.g. slot 2 when only `?1` and `?3` are used). -/
  referenced : Bool := true
  deriving DecidableEq, Repr

/-- A complete parameter context for a prepared statement with `n` parameter
slots (where `n` = the highest assigned 1-based index = parameter count).
Each `Fin n` maps to its slot metadata. -/
structure ParamContext (n : Nat) where
  /-- Metadata for each slot, indexed 0-based (`Fin n`). -/
  slot : Fin n → SlotInfo

/-- The trivial context for parameter-free SQL. -/
def ParamContext.empty : ParamContext 0 :=
  ⟨Fin.elim0⟩

-- ═══════════════════════════════════════════════════════════════════════════
-- § Resolution
-- ═══════════════════════════════════════════════════════════════════════════

/-- Mutable state during left-to-right parameter resolution, modelling
`sqlite3ExprAssignVarNumber` in `src/expr.c` of SQLite 3.54.1.

`nextIndex` tracks the highest 1-based index assigned so far (initially 0,
meaning no parameters). Anonymous `?` and first-occurrence named tokens
get `nextIndex + 1`; numbered `?NNN` may jump `nextIndex` to `NNN`.

`nameMap` records `(fullName, 1-based index)` for each named parameter's
first occurrence. Repeated occurrences of the same name reuse the recorded
index. The map keys include the prefix character: `:x` and `@x` are
distinct entries.

`slotRepresentative` records `(1-based index, representativeName)` for
the *first* token (numbered or named) that targets each slot. Anonymous
`?` does not register a representative. Once a slot has a representative,
later tokens targeting the same slot do not replace it. -/
structure ResolutionState where
  /-- Highest 1-based index assigned so far. Zero means no parameters. -/
  nextIndex : Nat := 0
  /-- `(fullName, 1-based index)` for each distinct named parameter. -/
  nameMap : List (String × Nat) := []
  /-- `(1-based index, representativeName)` for each slot's first
  targeting token. -/
  slotRepresentative : List (Nat × String) := []
  deriving Repr

/-- Initial state: no parameters assigned. -/
def ResolutionState.initial : ResolutionState := {}

/-- Register a representative name for a slot if it has none yet. -/
def registerRep (reps : List (Nat × String)) (slot : Nat) (name : String) :
    List (Nat × String) :=
  match reps.lookup slot with
  | some _ => reps        -- slot already has a representative
  | none   => (slot, name) :: reps

/-- Resolve one surface token, returning the updated state and the assigned
1-based slot index.

- **Anonymous** `?`: assigns `nextIndex + 1`, increments `nextIndex`.
  No representative name registered.
- **Numbered** `?NNN rawText`: assigns `NNN`, sets
  `nextIndex ← max nextIndex NNN`. Registers `rawText` as the
  representative for slot `NNN` if the slot has no representative yet.
- **Named** (first occurrence): assigns `nextIndex + 1`, records the
  name in `nameMap`, registers the full name as the representative for
  the new slot.
- **Named** (repeated): reuses the recorded index, state unchanged (the
  slot already has a representative from the first occurrence). -/
def ResolutionState.resolve (state : ResolutionState) (token : SurfaceToken) :
    ResolutionState × Nat :=
  match token with
  | .anonymous =>
    let idx := state.nextIndex + 1
    ({ nextIndex := idx,
       nameMap := state.nameMap,
       slotRepresentative := state.slotRepresentative }, idx)
  | .numbered n raw =>
    ({ nextIndex := max state.nextIndex n,
       nameMap := state.nameMap,
       slotRepresentative := registerRep state.slotRepresentative n raw }, n)
  | .named p sfx =>
    let fullName := p.char.toString ++ sfx
    match state.nameMap.lookup fullName with
    | some idx => (state, idx)
    | none =>
      let idx := state.nextIndex + 1
      ({ nextIndex := idx,
         nameMap := (fullName, idx) :: state.nameMap,
         slotRepresentative := registerRep state.slotRepresentative idx fullName }, idx)

/-- Resolve a list of surface tokens left to right, accumulating the final
state and the list of assigned 1-based indices (one per input token). -/
def ResolutionState.resolveAll (state : ResolutionState) :
    List SurfaceToken → ResolutionState × List Nat
  | [] => (state, [])
  | t :: ts =>
    let (state', idx) := state.resolve t
    let (finalState, idxs) := state'.resolveAll ts
    (finalState, idx :: idxs)

/-- Resolve a list of surface tokens from the initial state. -/
def resolveTokens (tokens : List SurfaceToken) : ResolutionState × List Nat :=
  ResolutionState.initial.resolveAll tokens

-- ═══════════════════════════════════════════════════════════════════════════
-- § Building the Context from Resolution
-- ═══════════════════════════════════════════════════════════════════════════

/-- Convert a 1-based SQLite parameter index to a 0-based `Fin n`.
Returns `none` if the index is out of range (< 1 or > n). -/
def sqliteIndexToFin (n : Nat) (sqliteIndex : Nat) : Option (Fin n) :=
  if h : 0 < sqliteIndex ∧ sqliteIndex ≤ n then
    some ⟨sqliteIndex - 1, by omega⟩
  else
    none

/-- Convert a 0-based `Fin n` to the corresponding 1-based SQLite index. -/
def finToSqliteIndex {n : Nat} (i : Fin n) : Nat :=
  i.val + 1

/-- Look up the representative name for a 1-based slot index from the
slot representative list. Returns the first entry whose key matches. -/
def nameForSlot (slotReps : List (Nat × String)) (sqliteIndex : Nat) : Option String :=
  slotReps.lookup sqliteIndex

/-- Check whether a 1-based index was explicitly assigned during resolution. -/
def isReferenced (indices : List Nat) (sqliteIndex : Nat) : Bool :=
  indices.any (· == sqliteIndex)

/-- Build slot metadata for one slot from resolution outputs. -/
def slotInfoFromResolution (slotReps : List (Nat × String))
    (indices : List Nat) (sqliteIndex : Nat) : SlotInfo where
  representativeName := nameForSlot slotReps sqliteIndex
  referenced := isReferenced indices sqliteIndex

/-- Build a complete `ParamContext` from the final resolution state and
the list of assigned indices. -/
def buildContext (finalState : ResolutionState) (indices : List Nat) :
    ParamContext finalState.nextIndex :=
  ⟨fun i => slotInfoFromResolution
    finalState.slotRepresentative indices (finToSqliteIndex i)⟩

-- ═══════════════════════════════════════════════════════════════════════════
-- § Binding
-- ═══════════════════════════════════════════════════════════════════════════

/-- The mode of parameter value passing.

- `hostBind`: typed values through `sqlite3_bind_*` (safe, preserves types).
- `textSubst`: string splicing into SQL text before parsing (conflates types,
  vulnerable to injection, semantically different from host binding).

This distinction is for analysis and documentation; the binding types below
model `hostBind`. -/
inductive BindingMode where
  /-- Typed host binding through `sqlite3_bind_*`. -/
  | hostBind
  /-- Textual substitution into the SQL string (not modeled here). -/
  | textSubst
  deriving DecidableEq, Repr

/-- Error from an out-of-range bind index. -/
inductive BindError where
  /-- The 1-based index was < 1 or > the parameter count. -/
  | range
  deriving DecidableEq, Repr

/-- A partial binding vector for `n` parameter slots. Each slot independently
carries a value or is unbound. SQLite interprets unbound slots as NULL at
runtime (`sqlite3_bind_null` is the default for new and reset statements).

This is the host-binding model: values are typed `Value` objects passed
through `sqlite3_bind_*`, not SQL text fragments. -/
structure PartialBinding (n : Nat) (Value : Type) where
  /-- Per-slot value. `none` = unbound (defaults to NULL at runtime). -/
  value : Fin n → Option Value

/-- A total binding vector: every slot carries a value. Use for strict
analysis modes that require all parameters to be supplied before execution,
or after closing a partial binding with explicit NULL for unbound slots.

The distinction between "unbound defaulting to NULL" (`PartialBinding` with
`none`) and "explicitly bound to NULL" (`TotalBinding` with a null value)
is intentional: some analyses reject unbound parameters even though SQLite
would silently use NULL. -/
structure TotalBinding (n : Nat) (Value : Type) where
  /-- Per-slot value. Every slot is supplied. -/
  value : Fin n → Value

/-- The trivial partial binding for parameter-free SQL. -/
def PartialBinding.nil {Value : Type} : PartialBinding 0 Value :=
  ⟨Fin.elim0⟩

/-- The trivial total binding for parameter-free SQL. -/
def TotalBinding.nil {Value : Type} : TotalBinding 0 Value :=
  ⟨Fin.elim0⟩

/-- A partial binding with all `n` slots unbound. -/
def PartialBinding.unbound (n : Nat) (Value : Type) : PartialBinding n Value :=
  ⟨fun _ => none⟩

/-- Set one slot to a value, leaving all other slots unchanged. -/
def PartialBinding.bind {n : Nat} {Value : Type}
    (binding : PartialBinding n Value) (i : Fin n) (v : Value) :
    PartialBinding n Value :=
  ⟨fun j => if j = i then some v else binding.value j⟩

/-- Clear one slot back to unbound, leaving all other slots unchanged.
This models `sqlite3_bind_null` or a reset that unbinds a single slot. -/
def PartialBinding.unbind {n : Nat} {Value : Type}
    (binding : PartialBinding n Value) (i : Fin n) :
    PartialBinding n Value :=
  ⟨fun j => if j = i then none else binding.value j⟩

/-- Bind a slot by 1-based SQLite index. Returns `BindError.range` if the
index is out of range. Models `sqlite3_bind_*(stmt, N, value)`. -/
def PartialBinding.bindAt {n : Nat} {Value : Type}
    (binding : PartialBinding n Value) (sqliteIndex : Nat) (v : Value) :
    Except BindError (PartialBinding n Value) :=
  match sqliteIndexToFin n sqliteIndex with
  | some i => .ok (binding.bind i v)
  | none   => .error .range

/-- Close a partial binding by substituting a default value for every unbound
slot. In SQLite runtime semantics, the default is the NULL value. The result
is a `TotalBinding` suitable for execution or strict analysis.

This is the **unbound ↦ NULL** semantics: `close nullValue` fills gaps with
the given null value. After closing, the distinction between "was unbound"
and "was explicitly bound to null" is erased. -/
def PartialBinding.close {n : Nat} {Value : Type} (nullValue : Value)
    (binding : PartialBinding n Value) : TotalBinding n Value :=
  ⟨fun i => (binding.value i).getD nullValue⟩

/-- Every slot is bound (the binding is total without needing a default).
This is the strict requirement for analyses that reject unbound parameters. -/
def PartialBinding.AllBound {n : Nat} {Value : Type}
    (binding : PartialBinding n Value) : Prop :=
  ∀ (i : Fin n), (binding.value i).isSome = true

/-- Extract a total binding from a partial binding that is known to be
fully bound. -/
def PartialBinding.toTotal {n : Nat} {Value : Type}
    (binding : PartialBinding n Value) (h : binding.AllBound) :
    TotalBinding n Value :=
  ⟨fun i => (binding.value i).get (by
    have := h i
    simp [Option.isSome_iff_exists] at this
    exact this.choose_spec ▸ rfl)⟩

/-- Change the value type of a total binding. -/
def TotalBinding.map {n : Nat} {A B : Type} (f : A → B)
    (binding : TotalBinding n A) : TotalBinding n B :=
  ⟨fun i => f (binding.value i)⟩

/-- Change the value type of a partial binding. -/
def PartialBinding.map {n : Nat} {A B : Type} (f : A → B)
    (binding : PartialBinding n A) : PartialBinding n B :=
  ⟨fun i => (binding.value i).map f⟩

-- ═══════════════════════════════════════════════════════════════════════════
-- § Parameter Footprint
-- ═══════════════════════════════════════════════════════════════════════════

/-- The set of parameter slots referenced by a subexpression, represented as
a membership predicate on `Fin n`. Compose with expression scope analysis
(coordinate with AST owner d3260f81) and index measure (coordinate with
limits owner 0e73747a, #9822). -/
def Footprint (n : Nat) := Fin n → Bool

/-- The empty footprint: no parameters referenced. -/
def Footprint.empty {n : Nat} : Footprint n := fun _ => false

/-- The full footprint: all parameters referenced. -/
def Footprint.full {n : Nat} : Footprint n := fun _ => true

/-- A single parameter. -/
def Footprint.singleton {n : Nat} (i : Fin n) : Footprint n :=
  fun j => j == i

/-- Union of two footprints. -/
def Footprint.union {n : Nat} (a b : Footprint n) : Footprint n :=
  fun i => a i || b i

/-- A footprint is contained in another. -/
def Footprint.subset {n : Nat} (a b : Footprint n) : Prop :=
  ∀ (i : Fin n), a i = true → b i = true

-- ═══════════════════════════════════════════════════════════════════════════
-- § Limits Coordination
-- ═══════════════════════════════════════════════════════════════════════════

/-! ### Limits (owned by #9822)

The upper bound on the parameter count `n` is `SQLITE_LIMIT_VARIABLE_NUMBER`
(category 9 of `sqlite3_limit()`). The default is **32766** for SQLite ≥ 3.32
(not the pre-3.32 value of 999). This is a per-connection value, adjustable
at runtime via `sqlite3_limit()` and clipped at compile time by
`SQLITE_MAX_VARIABLE_NUMBER`.

Limit checking is owned by `Silmaril.SQLite.Limits` (#9822, owner 0e73747a):
- `LimitProfile.variableNumber` carries the configured bound.
- `Adapter.HostParam.fromMaxSlot n` builds `FragmentMetrics` from the max
  resolved slot index.
- `fromMaxSlot_within` / `fromMaxSlot_exceeds` are the boundary theorems.

This module does **not** define or duplicate the limit constant. -/

-- ═══════════════════════════════════════════════════════════════════════════
-- § Well-formedness Properties (stated as Props)
-- ═══════════════════════════════════════════════════════════════════════════

/-- A resolution state has consistent names: each full name appears at most
once in the name map, mapping to a unique 1-based index. -/
def ResolutionState.NameConsistent (state : ResolutionState) : Prop :=
  ∀ (name : String) (idx1 idx2 : Nat),
    (name, idx1) ∈ state.nameMap → (name, idx2) ∈ state.nameMap → idx1 = idx2

/-- Every index in the name map is in `1..nextIndex`. -/
def ResolutionState.IndicesInRange (state : ResolutionState) : Prop :=
  ∀ (name : String) (idx : Nat),
    (name, idx) ∈ state.nameMap → 0 < idx ∧ idx ≤ state.nextIndex

/-- Each slot index appears at most once in the slot representative list. -/
def ResolutionState.SlotRepConsistent (state : ResolutionState) : Prop :=
  ∀ (slot : Nat) (name1 name2 : String),
    (slot, name1) ∈ state.slotRepresentative →
    (slot, name2) ∈ state.slotRepresentative → name1 = name2

/-- The initial state is consistent. -/
theorem ResolutionState.initial_nameConsistent :
    ResolutionState.initial.NameConsistent := by
  intro _ _ _ h; simp [ResolutionState.initial] at h

/-- The initial state has indices in range (vacuously). -/
theorem ResolutionState.initial_indicesInRange :
    ResolutionState.initial.IndicesInRange := by
  intro _ _ h; simp [ResolutionState.initial] at h

/-- The initial state has consistent slot representatives (vacuously). -/
theorem ResolutionState.initial_slotRepConsistent :
    ResolutionState.initial.SlotRepConsistent := by
  intro _ _ _ h; simp [ResolutionState.initial] at h

-- ═══════════════════════════════════════════════════════════════════════════
-- § AST Bridge (coordinate with d3260f81, 96a2a474)
-- ═══════════════════════════════════════════════════════════════════════════

/-! ### Parameter dimension of the scoped SQL AST

The scoped SQL AST (`Silmaril.SQLite.SQL.Expr`) is independently parametric in
a `Param` type on the `Expr.param` constructor. This module's types plug into
that dimension at four points in the resolution pipeline:

| AST `Param` instantiation   | Stage | Description |
|------------------------------|-------|-------------|
| `SurfaceToken`               | Pre-resolution | Surface syntax before slot assignment |
| `Nat`                        | Raw indices | 1-based `?N` slots (the `*Str` default) |
| `Fin n` / `ResolvedParam n …`| Resolved | Bounded indices after resolution |
| `Empty`                      | Closed | Parameter-free (`Closed*Str`) |

The planned `Expr.mapParam` traversal (d3260f81) composes with:
- `resolveParam` below: convert surface tokens to raw 1-based indices
- `sqliteIndexToFin`: convert raw indices to bounded `Fin n`
- `ResolvedParam.ofFin`: lift a bare index to a resolved param with no name

The substitution owner (96a2a474) uses `Col = Empty` to close column
references; `Param = Empty` follows the same structural pattern independently.
Neither module duplicates the other's slot allocation or semantic substitution.

**Bindings compose with resolved ASTs.** An `Expr ... (Fin n)` or
`Expr ... (ResolvedParam n String)` carries slot indices that directly index
into a `PartialBinding n Value` or `TotalBinding n Value`. -/

/-- Convert a `SurfaceToken` to its assigned 1-based index using a resolution
state. This is the per-leaf function that the future `Expr.mapParam` traversal
will apply to convert `Expr ... SurfaceToken` → `Expr ... Nat`.

Returns the updated state and the assigned index. The state must be threaded
left-to-right across the expression; this is `ResolutionState.resolve`
re-exported under the bridge name for clarity. -/
def resolveParam (state : ResolutionState) (token : SurfaceToken) :
    ResolutionState × Nat :=
  state.resolve token

/-- Convert a raw 1-based index (as the AST uses with `Param = Nat`) to a
bounded `Fin n` index suitable for binding lookup. This is the per-leaf
function for converting `Expr ... Nat` → `Option (Expr ... (Fin n))`.

Returns `none` for out-of-range indices (< 1 or > n). -/
def narrowParam (n : Nat) (sqliteIndex : Nat) : Option (Fin n) :=
  sqliteIndexToFin n sqliteIndex

/-- Lift a bounded index to a `ResolvedParam` carrying the representative
name from the resolution context. This enriches `Expr ... (Fin n)` →
`Expr ... (ResolvedParam n String)` using slot metadata. -/
def enrichParam {n : Nat} (ctx : ParamContext n) (i : Fin n) :
    ResolvedParam n String :=
  ⟨i, (ctx.slot i).representativeName⟩

-- ═══════════════════════════════════════════════════════════════════════════
-- § Literal Leaf Sum (coordinate with 96a2a474 tiny SELECT)
-- ═══════════════════════════════════════════════════════════════════════════

/-! ### Parameterized literal leaf

The tiny SELECT fragment (`Silmaril.Relational.Select`, 96a2a474) parameterizes
`Expr Col Lit` over a literal type `Lit` with an interpretation function
`interpLit : Lit → V`. To model expressions that contain both scalar constants
and already-resolved host parameter references, instantiate `Lit` with
`ParamLit Scalar n`:

- `ParamLit.scalar v` — a scalar literal (e.g. an integer, text, NULL)
- `ParamLit.param i` — a resolved parameter slot (`Fin n`)

The evaluator's `interpLit` becomes `ParamLit.interp interpScalar binding`,
which passes scalar values through and looks up parameter slots in the
binding vector. This keeps slot allocation and resolution in this module's
core (`resolveTokens`, `PartialBinding`, `TotalBinding`) while the tiny
SELECT sees only resolved indices through its `Lit` parameter.

When `n = 0` the `param` branch is unreachable (`Fin 0` is empty), so
`ParamLit Scalar 0` is effectively `Scalar` — the parameter-free case,
matching the `Param = Empty` / `Col = Empty` pattern of both ASTs. -/

/-- A literal leaf that is either a scalar constant or a resolved parameter
reference. Instantiate `Lit := ParamLit Scalar n` in the tiny SELECT's
`Expr Col Lit` to represent expressions whose leaves are either concrete
values or bound parameter slots.

The `Scalar` type is the base literal type (e.g. `SqlValue`, `Literal`).
The parameter index `Fin n` is the resolved 0-based slot from this module's
resolution pipeline. -/
inductive ParamLit (Scalar : Type) (n : Nat) where
  /-- A concrete scalar literal. -/
  | scalar (value : Scalar)
  /-- A resolved parameter reference into a binding vector. -/
  | param (index : Fin n)
  deriving DecidableEq, Repr

/-- Interpret a `ParamLit` by passing scalars through an interpretation
function and looking up parameters in a total binding. This is the
`interpLit` argument for the tiny SELECT's evaluator:

```
Expr.eval lookupCol (ParamLit.interp interpScalar binding)
``` -/
def ParamLit.interp {Scalar : Type} {n : Nat} {V : Type}
    (interpScalar : Scalar → V) (binding : TotalBinding n V) :
    ParamLit Scalar n → V
  | .scalar v => interpScalar v
  | .param i  => binding.value i

/-- Interpret against a partial binding, substituting a default value for
unbound slots. This models SQLite's runtime semantics where unbound
parameters read as NULL. -/
def ParamLit.interpPartial {Scalar : Type} {n : Nat} {V : Type}
    (interpScalar : Scalar → V) (binding : PartialBinding n V)
    (nullValue : V) : ParamLit Scalar n → V
  | .scalar v => interpScalar v
  | .param i  => (binding.value i).getD nullValue

/-- Map over the parameter index, preserving scalar literals. This is the
`Lit`-level analogue of the canonical AST's `Expr.mapParam`. -/
def ParamLit.mapParam {Scalar : Type} {n m : Nat} (f : Fin n → Fin m) :
    ParamLit Scalar n → ParamLit Scalar m
  | .scalar v => .scalar v
  | .param i  => .param (f i)

/-- Map over the scalar type, preserving parameter references. -/
def ParamLit.mapScalar {A B : Type} {n : Nat} (f : A → B) :
    ParamLit A n → ParamLit B n
  | .scalar v => .scalar (f v)
  | .param i  => .param i

/-- Inject a plain scalar value. -/
def ParamLit.ofScalar {Scalar : Type} {n : Nat} (v : Scalar) :
    ParamLit Scalar n :=
  .scalar v

/-- Inject a parameter reference. -/
def ParamLit.ofParam {Scalar : Type} {n : Nat} (i : Fin n) :
    ParamLit Scalar n :=
  .param i

/-- Extract the scalar value from a parameter-free literal. When `n = 0`
the `param` branch is unreachable, so every `ParamLit Scalar 0` is a
scalar — the parameter-free case. -/
def ParamLit.toScalar {Scalar : Type} : ParamLit Scalar 0 → Scalar
  | .scalar v => v
  | .param i  => Fin.elim0 i

-- ═══════════════════════════════════════════════════════════════════════════
-- § Bind Adapter (coordinate with Substitution #9840)
-- ═══════════════════════════════════════════════════════════════════════════

/-! ### Connecting SQLite bind calls to substitution environments

The substitution module (`Silmaril.SQLite.Relational.Substitution`, #9840)
defines:

- `Env P := P → SqlValue` — total binding environment
- `PartialEnv P := P → Option SqlValue` — partial binding environment
- `Expr.close (env : Env P) : Expr P → ClosedExpr` — replace params with literals
- `eval(close env e, row) = evalParameterized env row e` — the core law

This module's concrete SQLite bind model (`PartialBinding`, `TotalBinding`,
`bindAt` with 1-based index checking) produces the same function types when
`P = Fin n` and `Value = SqlValue`:

- `TotalBinding n SqlValue` has `.value : Fin n → SqlValue` = `Env (Fin n)`
- `PartialBinding n SqlValue` has `.value : Fin n → Option SqlValue` = `PartialEnv (Fin n)`

The adapter is structurally trivial: `.value` extraction. No AST types are
duplicated — the substitution module owns `Expr P`, `close`, `rename`,
`evalWith` and their laws; this module owns slot allocation, resolution and
the concrete `sqlite3_bind_*` model.

**Pipeline.** A concrete SQLite prepared statement execution goes through:

1. Parse → surface tokens in expressions
2. `resolveTokens` → 1-based indices, parameter count `n`
3. `sqlite3_bind_*` calls → build `PartialBinding n SqlValue` via `bindAt`
4. Close → `TotalBinding n SqlValue` via `PartialBinding.close .null`
5. Extract `.value : Fin n → SqlValue` as `Env (Fin n)`
6. Apply substitution: `Expr.close env e` or `evalParameterized env row e`

Steps 1–4 are owned here; steps 5–6 are owned by the substitution module.
The handoff is at the `Env (Fin n)` boundary. -/

/-- Extract the total binding function for use as a substitution environment.
When `Value = SqlValue` and the substitution module's `Env (Fin n)` is
`Fin n → SqlValue`, this is the identity unwrapping.

```
-- After building bindings via bindAt and closing:
let env := totalBinding.toEnv  -- Fin n → SqlValue
-- Feed to substitution module:
-- (expr.close env).eval row = expr.evalParameterized env row
``` -/
def TotalBinding.toEnv {n : Nat} {Value : Type}
    (binding : TotalBinding n Value) : Fin n → Value :=
  binding.value

/-- Extract the partial binding function for use as a partial substitution
environment. When `Value = SqlValue`, this matches the substitution module's
`PartialEnv (Fin n) = Fin n → Option SqlValue`. -/
def PartialBinding.toPartialEnv {n : Nat} {Value : Type}
    (binding : PartialBinding n Value) : Fin n → Option Value :=
  binding.value

/-- Build a substitution environment from a partial binding by closing
unbound slots with a default value. This is the SQLite semantics path:
unbound parameters read as NULL. The result is a total environment
suitable for the substitution module's `Expr.close`. -/
def PartialBinding.toEnv {n : Nat} {Value : Type}
    (binding : PartialBinding n Value) (nullValue : Value) :
    Fin n → Value :=
  (binding.close nullValue).value

/-- Build a substitution environment from a partial binding and a
`ParamContext`, resolving parameter references by their slot index.
This extends the basic `toEnv` with metadata awareness but produces
the same environment values — the name is informational, not part of
the lookup. -/
def PartialBinding.toEnvWith {n : Nat} {Value : Type}
    (binding : PartialBinding n Value) (nullValue : Value)
    (_ctx : ParamContext n) : Fin n → Value :=
  binding.toEnv nullValue

/-- For `ResolvedParam n Name` as the substitution module's parameter type
`P`, build an environment that ignores the name metadata and looks up by
slot index. This witnesses that the runtime identity is the index, not
the name: `:x` and `@x` at the same slot get the same value. -/
def TotalBinding.envForResolved {n : Nat} {Value Name : Type}
    (binding : TotalBinding n Value) : ResolvedParam n Name → Value :=
  fun rp => binding.value rp.index

/-- Partial variant: resolve `ResolvedParam` references against a partial
binding, returning `none` for unbound slots. -/
def PartialBinding.partialEnvForResolved {n : Nat} {Value Name : Type}
    (binding : PartialBinding n Value) : ResolvedParam n Name → Option Value :=
  fun rp => binding.value rp.index

end Silmaril.SQLite.Relational.Parameter
