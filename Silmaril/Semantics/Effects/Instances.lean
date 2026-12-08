module

public import Silmaril.Semantics.Effects.Reachability
public import Silmaril.Prelude.NSet.Defs
public import Silmaril.Semantics.Effects.Examples
public import Silmaril.Semantics.ElgotMonads.Thms
public import Silmaril.Prelude.ChoiceMonad.Concrete.Thms

/-!
# Concrete Observer Instances

This file provides checked instances of effect and nondeterminism observers for
the standard monads in the library, plus examples of Elgot iteration observers.

## Option

`Option α` represents optional results: `some a` for a successful value, `none` for
"no value" / "failure" / "undefined".

**`none` as an interpretation**: `none` is the sole "failure" constructor in `Option`.
Any interpretation ("absent value", "undefined", "error") would satisfy the same bind
law `none >>= f = none`. `Option` carries no mechanism to distinguish these; that
would require distinct constructors (e.g. `none | error ε | diverge`). Similarly,
`Option` cannot model non-termination at all — every `Option` computation terminates.
See `option_none_bind_absorbs` and the note in that theorem.

Instances:
- `optionValsObserver`: `vals (some a) = {a}`, `vals none = ∅`. Exact bind.
- `optionNoneObserver`: `eff x = (x = none)`. Prop-valued "hit none" effect, unrestricted.
- `optionNoneReachableObserver`: same effect, reachable-strengthened
  (`ReachableEffectObserver`).
- `option_none_exact_OR`: exact OR law `eff(x >>= f) ↔ eff x ∨ ∃ a ∈ vals x, eff(f a)`.

## Except

`Except ε α` represents computations that may raise an error of type `ε`:
`Except.ok a` = success, `Except.error e` = failure with error `e`.

**No repo-wide `Result` alias**: the repository's `Result` types in `Cerberus` are
domain-specific; there is no library-wide `abbrev Result := Except`. This module uses
Lean's standard `Except ε` directly.

Instances:
- `exceptValsObserver`: `vals (ok a) = {a}`, `vals (error e) = ∅`.
- `exceptErrorsObserver`: `eff x = {e | x = Except.error e}` ∈ `Set ε`. Exact join.
- `exceptReachableErrorsObserver`: same `Set ε` effect, reachable-strengthened.
- `exceptIsError`: Prop-valued "hit error" effect (`True` on error, `False` on ok).
- `exceptIsErrorObserver`, `exceptIsErrorReachableObserver`: Prop observers.
- `except_isError_exact_OR`: exact OR law.

## NSet

`NSet α` is the genuine nonempty-set monad with bind `⋃ a ∈ s, f a`.
Since `NSet α` is always nonempty, the guarded lower law always applies.

## Elgot loop observer

The `Iterate` typeclass gives `iter : (A → m (B ⊕ A)) → A → m B` as the least-fixed-point
iteration. For `SetM`, `b ∈ iter f a ↔ Runs f a b` where `Runs` records finite successful
executions. The key Elgot fixpoint law is:
  `iter f a = f a >>= Sum.elim pure (iter f)`

**Divergence in SetM**: "divergence" at `a` under body `f` means `(iter f a).run = ∅`:
no finite run completes. This is *not* a labeled token in `SetM` — it is an implicit
absence. The `SumSetM {PUnit}` construction from `Examples.lean` provides labeled
divergence via `Sum.inr ()`.

**Fixed-point predicate vs divergence**: A term `x` satisfying `x >>= f = x` for some
`f : α → m α` is a *fixed point* of `f`, not necessarily divergent. For instance
`pure a >>= (fun _ => pure a) = pure a` is a fixed point (terminates). The divergence
observer (empty run set) is a semantic property of `iter`, not a syntactic fixed-point
condition.

Instances:
- `countDown`: concrete terminating loop `f : ℕ → SetM (PUnit ⊕ ℕ)`.
- `alwaysLoop`: loop body always takes `Sum.inr`; `(iter alwaysLoop a).run = ∅`.
  **Caveat**: empty run set means *no terminating execution*; it covers both genuine
  infinite loops and deadlocked branches (e.g. `fun _ => ∅`). The `InfinitePath`
  predicate below is the stronger witness for a genuine infinite execution chain.
- `InfinitePath f a`: a Nat-indexed sequence `path : ℕ → A` with `path 0 = a` and
  `Sum.inr (path (n+1)) ∈ (f (path n)).run` for all `n`. This models a genuine
  infinite unfolding, not just empty termination.
- `alwaysLoop_has_infinite_path`: `alwaysLoop` has the constant path `n ↦ a`.
- `countDown_no_infinite_path_all`: `countDown` has no infinite path from any `n`
  (the path hits a `Sum.inl` terminator within `n+1` steps).
-/

@[expose] public section

namespace Silmaril.Effects.Instances

open Silmaril.Elgot.Nondet (mem_bind_iff mem_pure_iff mem_pure mem_iter_iff fixpoint Runs)
open Silmaril.Elgot (iter)
open scoped Silmaril.Elgot.Nondet

universe u

/-! ## Option -/

section

/-- Reachable values of an `Option` computation. -/
def optionVals {α : Type u} : Option α → Set α
  | none => ∅
  | some a => {a}

/-- For `Option`, the bind gives exact vals equality:
`vals(x >>= f) = ⋃ a ∈ vals x, vals(f a)`. -/
theorem option_vals_bind_exact {α β : Type u} (x : Option α) (f : α → Option β) :
    optionVals (x >>= f) = ⋃ a ∈ optionVals x, optionVals (f a) := by
  cases x with
  | none =>
    simp [optionVals]
  | some a =>
    show optionVals (f a) = ⋃ a' ∈ optionVals (some a), optionVals (f a')
    simp only [optionVals, Set.biUnion_singleton]

/-- `Option` as a `ValsObserver` with `vals (some a) = {a}`, `vals none = ∅`.

The bind gives exact equality (not just ⊆), making both laws hold with equality.
The guarded lower bound holds because `vals (some a) = {a}` is nonempty:
any element of `⋂ a ∈ {a}, vals(f a) = vals(f a)` belongs to `vals(f a) = vals(some a >>= f)`. -/
def optionValsObserver : ValsObserver Option where
  vals := optionVals
  union_upper x f := (option_vals_bind_exact x f).le
  inter_lower_nonempty x f hn b hb := by
    rw [option_vals_bind_exact]
    cases x with
    | none => exact absurd hn (by simp [optionVals])
    | some a =>
      simp only [optionVals, Set.biUnion_singleton]
      exact (Set.mem_iInter₂.mp hb) a (Set.mem_singleton a)

/-! **Interpretation note on `Option.none`**

`none >>= f = none` is the standard absorbing-zero law for `Option`; it holds for every
choice of continuation `f`. This same equation holds whether `none` is interpreted as
"absent value", "failure", or any other absence. `Option` has only one "failure"
constructor, so it cannot distinguish these interpretations — that would require a richer
type with distinct constructors (e.g. `some α | error ε | diverge`). Additionally,
`Option` cannot express non-termination at all; every `Option` computation terminates.
-/

/-- `none >>= f = none`: the standard absorbing law for `Option`.

**Interpretation**: this is a bind law, not a proof that distinguishes `none`-as-error
from `none`-as-divergence. Both interpretations satisfy this equation; `Option` cannot
separate them from the value alone. -/
theorem option_none_bind_absorbs {α β : Type u} (f : α → Option β) :
    (none : Option α) >>= f = none :=
  rfl

/-- The **"hit none" Prop effect**: `eff x = (x = none)`. -/
def optionIsNone {α : Type u} (x : Option α) : Prop := x = none

/-- Exact OR law for the "hit none" effect:
  `(x >>= f) = none ↔ x = none ∨ ∃ a ∈ optionVals x, f a = none` -/
theorem option_none_exact_OR {α β : Type u} (x : Option α) (f : α → Option β) :
    (x >>= f) = none ↔ x = none ∨ ∃ a ∈ optionVals x, f a = none := by
  cases x with
  | none => simp [optionVals]
  | some a => simp [optionVals]

/-- The "hit none" effect as an `EffectObserver` (unrestricted index bounds).

`join_upper`: if `x >>= f = none` then `x = none` or some continuation `f a = none`.
`meet_lower`: if `x = none` (and hence all continuations are irrelevant), then `x >>= f = none`. -/
def optionNoneObserver : EffectObserver Option Prop where
  eff := optionIsNone
  join_upper x f h := by
    cases x with
    | none => exact Or.inl rfl
    | some a => exact Or.inr (le_iSup (fun a' => optionIsNone (f a')) a h)
  meet_lower x f h := by
    obtain ⟨rfl, _⟩ := h; rfl

/-- The "hit none" effect as a `ReachableEffectObserver` using `optionVals`.

The reachable meet-lower is strictly sharper: it requires only `∀ a ∈ optionVals x, f a = none`
rather than `∀ a, f a = none`. This matters when `optionVals x = ∅` (i.e. `x = none`):
the subtype iInf is then `⊤ = True`, automatically satisfying the lower bound. -/
def optionNoneReachableObserver : ReachableEffectObserver Option Prop where
  eff := optionIsNone
  vals := optionVals
  reachable_join_upper x f h := by
    cases x with
    | none => exact Or.inl rfl
    | some a => exact Or.inr (le_iSup (fun a' : {a' // a' ∈ optionVals (some a)} => optionIsNone (f a'.1)) ⟨a, rfl⟩ h)
  reachable_meet_lower x f h := by
    -- h : x = none ∧ ∀ (a : {a // a ∈ optionVals x}), f a.1 = none
    obtain ⟨rfl, _⟩ := h; rfl

end

/-! ## Except -/

section

/-- Reachable values of an `Except ε` computation. -/
def exceptVals {ε α : Type u} : Except ε α → Set α
  | Except.error _ => ∅
  | Except.ok a => {a}

/-- Reachable error tokens of an `Except ε` computation. -/
def exceptErrors {ε α : Type u} : Except ε α → Set ε
  | Except.error e => {e}
  | Except.ok _ => ∅

/-- For `Except ε`, the bind gives exact vals equality:
`vals(x >>= f) = ⋃ a ∈ vals x, vals(f a)`. -/
theorem except_vals_bind_exact {ε α β : Type u} (x : Except ε α) (f : α → Except ε β) :
    exceptVals (x >>= f) = ⋃ a ∈ exceptVals x, exceptVals (f a) := by
  cases x with
  | error e => simp [Bind.bind, Except.bind, exceptVals]
  | ok a => simp [Bind.bind, Except.bind, exceptVals]

/-- `Except ε` as a `ValsObserver`. -/
def exceptValsObserver (ε : Type u) : ValsObserver (Except ε) where
  vals := exceptVals
  union_upper x f := (except_vals_bind_exact x f).le
  inter_lower_nonempty x f hn b hb := by
    rw [except_vals_bind_exact]
    cases x with
    | error e => exact absurd hn (by simp [exceptVals])
    | ok a =>
      simp only [exceptVals, Set.biUnion_singleton]
      exact (Set.mem_iInter₂.mp hb) a (Set.mem_singleton a)

/-- **Exact error join law**:
  `errors(x >>= f) = errors x ∪ ⋃ a ∈ vals x, errors(f a)`

- If `x = error e`: `errors(error e >>= f) = {e} = {e} ∪ ⋃ a ∈ ∅, errors(f a)`.
- If `x = ok a`: `errors(f a) = ∅ ∪ ⋃ a ∈ {a}, errors(f a) = errors(f a)`. -/
theorem except_errors_exact {ε α β : Type u} (x : Except ε α) (f : α → Except ε β) :
    exceptErrors (x >>= f) =
      exceptErrors x ∪ ⋃ a ∈ exceptVals x, exceptErrors (f a) := by
  cases x with
  | error e => simp [Bind.bind, Except.bind, exceptErrors, exceptVals]
  | ok a => simp only [Bind.bind, Except.bind, exceptErrors, exceptVals,
               Set.empty_union, Set.biUnion_singleton]

/-- `Except ε` has an error effect observer valued in `Set ε`.

The `join_upper` and `meet_lower` laws follow from `except_errors_exact` via the
exact equality, together with the unrestricted index bound. -/
def exceptErrorsObserver (ε : Type u) : EffectObserver (Except ε) (Set ε) where
  eff := exceptErrors
  join_upper x f := by
    rw [except_errors_exact x f]
    apply Set.union_subset_union_right
    intro e he
    simp only [Set.mem_iUnion, exists_prop] at he
    obtain ⟨a, _, he⟩ := he
    exact le_iSup (fun a => exceptErrors (f a)) a he
  meet_lower x f := by
    apply le_trans inf_le_left
    rw [except_errors_exact x f]
    exact Set.subset_union_left

/-- `Except ε` has a reachable effect observer with the exact error bound.
The reachable join-upper is tighter: it ranges over `vals x` only. -/
def exceptReachableErrorsObserver (ε : Type u) : ReachableEffectObserver (Except ε) (Set ε) where
  eff := exceptErrors
  vals := exceptVals
  reachable_join_upper x f := by
    rw [except_errors_exact x f]
    apply Set.union_subset_union_right
    intro e he
    simp only [Set.mem_iUnion, exists_prop] at he
    obtain ⟨a, ha, he⟩ := he
    simp only [Set.iSup_eq_iUnion, Set.mem_iUnion, Subtype.exists, exists_prop]
    exact ⟨a, ha, he⟩
  reachable_meet_lower x f := by
    apply le_trans inf_le_left
    rw [except_errors_exact x f]
    exact Set.subset_union_left

/-- The **"hit error" Prop effect**: `True` on `Except.error`, `False` on `Except.ok`. -/
def exceptIsError {ε α : Type u} : Except ε α → Prop
  | Except.error _ => True
  | Except.ok _ => False

/-- Exact OR law for the "hit error" effect:
  `exceptIsError(x >>= f) ↔ exceptIsError x ∨ ∃ a ∈ exceptVals x, exceptIsError(f a)` -/
theorem except_isError_exact_OR {ε α β : Type u} (x : Except ε α) (f : α → Except ε β) :
    exceptIsError (x >>= f) ↔ exceptIsError x ∨ ∃ a ∈ exceptVals x, exceptIsError (f a) := by
  cases x with
  | error e => simp [Bind.bind, Except.bind, exceptIsError, exceptVals]
  | ok a => simp [Bind.bind, Except.bind, exceptIsError, exceptVals, Set.mem_singleton_iff]

/-- `Except ε` has a Prop-valued "hit error" effect observer (unrestricted). -/
def exceptIsErrorObserver (ε : Type u) : EffectObserver (Except ε) Prop where
  eff := exceptIsError
  join_upper x f h := by
    rw [except_isError_exact_OR] at h
    rcases h with h | ⟨a, _, ha⟩
    · exact Or.inl h
    · exact Or.inr (le_iSup (fun a' => exceptIsError (f a')) a ha)
  meet_lower x f h := by
    obtain ⟨hx, _⟩ := h
    rw [except_isError_exact_OR]
    cases x with
    | error e => exact Or.inl trivial
    | ok a => exact absurd hx (by simp [exceptIsError])

/-- `Except ε` has a Prop-valued "hit error" `ReachableEffectObserver` using `exceptVals`.

The exact OR law gives the reachable join-upper directly:
  `eff(x >>= f) ↔ eff x ∨ ∃ a ∈ vals x, eff(f a)` -/
def exceptIsErrorReachableObserver (ε : Type u) : ReachableEffectObserver (Except ε) Prop where
  eff := exceptIsError
  vals := exceptVals
  reachable_join_upper x f h := by
    rw [except_isError_exact_OR] at h
    rcases h with h | ⟨a, ha, hfa⟩
    · exact Or.inl h
    · exact Or.inr (le_iSup (fun a' : {a' // a' ∈ exceptVals x} => exceptIsError (f a'.1)) ⟨a, ha⟩ hfa)
  reachable_meet_lower x f h := by
    obtain ⟨hx, _⟩ := h
    rw [except_isError_exact_OR]
    cases x with
    | error e => exact Or.inl trivial
    | ok a => exact absurd hx (by simp [exceptIsError])

end

/-! ## NSet -/

section

open Silmaril.NSet

/-- `NSet` as a `ValsObserver` with `vals s = (s : Set α)`.

The bind `NSet.bind s f` satisfies `(NSet.bind s f : Set _) = ⋃ a ∈ (s : Set _), (f a : Set _)`
by `NSet.coe_bind`. Since `NSet α` is always nonempty, the guarded lower bound always applies. -/
def nsetValsObserver : ValsObserver NSet where
  vals s := (s : Set _)
  union_upper s f b hb := by
    change b ∈ (NSet.bind s f : Set _) at hb
    rwa [NSet.coe_bind] at hb
  inter_lower_nonempty s f hne b hb := by
    obtain ⟨a, ha⟩ := hne
    change b ∈ (NSet.bind s f : Set _)
    rw [NSet.coe_bind]
    simp only [Set.mem_iUnion, exists_prop]
    exact ⟨a, ha, (Set.mem_iInter₂.mp hb) a ha⟩

/-- NSet vals bind is exact. -/
theorem nset_vals_bind_exact {α β : Type u} (s : NSet α) (f : α → NSet β) :
    (nsetValsObserver.vals (s >>= f) : Set β) =
    ⋃ a ∈ (nsetValsObserver.vals s : Set α), nsetValsObserver.vals (f a) := by
  change (NSet.bind s f : Set β) = ⋃ a ∈ (↑s : Set α), ↑(f a)
  exact NSet.coe_bind s f

/-- Since every `NSet` is nonempty, the guarded lower bound always applies. -/
theorem nset_inter_lower_always {α β : Type u} (s : NSet α) (f : α → NSet β) :
    ⋂ a ∈ (nsetValsObserver.vals s : Set α), nsetValsObserver.vals (f a) ⊆
    nsetValsObserver.vals (s >>= f) :=
  nsetValsObserver.inter_lower_nonempty s f s.nonempty

end

/-! ## Elgot iteration observer -/

section

/-!
### Iteration API review

The key APIs from `Silmaril.Semantics.ElgotMonads.Thms`:
- `Elgot.Iterate.iter`: the iteration operator
- `Elgot.Nondet.mem_iter_iff`: `b ∈ₘ iter f a ↔ Runs f a b`
- `Elgot.Nondet.fixpoint`: `iter f = fun a ↦ f a >>= Sum.elim pure (iter f)`
- `Elgot.Nondet.naturality`: `(iter f >=> g) = iter (mapReturn f g)`
- `Runs.done`: `Sum.inl b ∈ₘ f a → Runs f a b`
- `Runs.more`: `Sum.inr a' ∈ₘ f a → Runs f a' b → Runs f a b`

For `SetM`:
- `(iter f a).run = {b | Runs f a b}` (finite successful executions).
- **Divergence in SetM** = `(iter f a).run = ∅`: no finite run completes.
  This is an *implicit* absence, not a labeled token.
  It cannot be distinguished from "no initial steps" without examining `f a`.

**Comparison with `SumSetM {PUnit}`**: if `f : A → SumSetM PUnit (B ⊕ A)` can
produce `Sum.inr ()` as a labeled "step timed out/diverged" outcome, the observer
`sumSetMExtendedValsObserver PUnit` tracks it explicitly. This is distinct from
`SetM`, where `Sum.inr ()` would be a *recursive call* (not a termination token).
-/

/-- The **termination effect** for `SetM`: `eff(iter f a) = (iter f a).run.Nonempty`.
This is `setMNonemptyObserver` applied to the result of iteration. -/
theorem setM_iter_nonempty_iff {A B : Type u} (f : A → _root_.SetM (B ⊕ A)) (a : A) :
    (Silmaril.Effects.Examples.setMNonemptyObserver.eff (iter f a) : Prop) ↔
    ∃ b, Runs f a b := by
  show (iter f a).run.Nonempty ↔ ∃ b, Runs f a b
  exact Iff.rfl

/-- The fixpoint equation for `SetM` iteration (from `LawfulElgotMonad.fixpoint`):
  `iter f a = f a >>= Sum.elim pure (iter f)`

This shows that one step of `f` unfolds the iteration: normal results (`Sum.inl b`)
return `b` immediately, and recursive calls (`Sum.inr a'`) continue with `iter f a'`. -/
theorem setM_iter_fixpoint {A B : Type u} (f : A → _root_.SetM (B ⊕ A)) :
    iter f = fun a ↦ f a >>= Sum.elim pure (iter f) :=
  fixpoint f

/-!
### Concrete loop examples
-/

/-- A **terminating countdown**: the loop body decrements a counter, terminating at 0.
`countDown 0 = {Sum.inl ()}` (return), `countDown (n+1) = {Sum.inr n}` (recurse).

This is a nontrivial Elgot iteration: the fixpoint equation unfolds to a finite chain
`iter countDown 3 = countDown 3 >>= Sum.elim pure (iter countDown)
                  = {Sum.inr 2} >>= ... = iter countDown 2 = ...
                  = iter countDown 0 = {()}` -/
def countDown : Nat → _root_.SetM (PUnit ⊕ Nat)
  | 0 => ({Sum.inl ()} : Set _)
  | n + 1 => ({Sum.inr n} : Set _)

/-- The countdown terminates at 0 with `()`. -/
theorem runs_countDown_zero : Runs countDown 0 () :=
  Runs.done (by simp [countDown, SetM.run])

/-- The countdown from `n+1` runs by decrementing. -/
theorem runs_countDown_succ (n : Nat) (h : Runs countDown n ()) :
    Runs countDown (n + 1) () :=
  Runs.more (by simp [countDown, SetM.run]) h

/-- Countdown from any `n` terminates with `()` (inductive). -/
theorem runs_countDown_all (n : Nat) : Runs countDown n () := by
  induction n with
  | zero => exact runs_countDown_zero
  | succ n ih => exact runs_countDown_succ n ih

/-- The iteration of countdown from `n` has `()` in its run set. -/
theorem iter_countDown_nonempty (n : Nat) :
    PUnit.unit ∈ₘ iter countDown n :=
  (mem_iter_iff countDown n ()).mpr (runs_countDown_all n)

/-- A **purely diverging loop**: the loop body always recurses, never returning.
`alwaysLoop a = {Sum.inr a}` for all `a`. -/
def alwaysLoop {A : Type u} : A → _root_.SetM (PUnit ⊕ A) :=
  fun a => ({Sum.inr a} : Set _)

/-- **No `Runs` for `alwaysLoop`**: no finite run of `alwaysLoop` ever reaches a result. -/
theorem not_runs_alwaysLoop {A : Type u} (a : A) (b : PUnit) :
    ¬ Runs (alwaysLoop (A := A)) a b := by
  intro h
  induction h with
  | done h => simp [alwaysLoop, SetM.run] at h
  | more h _ ih => exact ih

/-- **Iteration of `alwaysLoop` has empty run set**: no terminating execution exists.
This demonstrates "divergence" in `SetM` as an implicit empty outcome set. -/
theorem iter_alwaysLoop_empty {A : Type u} (a : A) :
    (iter (alwaysLoop (A := A)) a).run = ∅ := by
  ext b
  simp only [Set.mem_empty_iff_false, iff_false]
  intro h
  exact not_runs_alwaysLoop a b ((mem_iter_iff alwaysLoop a b).mp h)

/-!
### InfinitePath: genuine infinite execution witness

`iter_alwaysLoop_empty` shows that no *terminating* run exists, but an empty run set
is consistent with both a genuine infinite loop **and** a deadlocked branch
(e.g. `fun a => ∅`). The `InfinitePath` predicate is the stronger witness: it
records an explicit Nat-indexed sequence of recursive steps, proving that the loop
can always make forward progress via `Sum.inr` transitions.
-/

/-- An **infinite path** through an iteration body `f` starting at `a`:
a function `path : ℕ → A` with `path 0 = a` and
`Sum.inr (path (n+1)) ∈ (f (path n)).run` for every `n`.

This witnesses a genuine infinite execution: the computation always takes another
`Sum.inr` step and never reaches a `Sum.inl` terminator. -/
def InfinitePath {A B : Type u} (f : A → _root_.SetM (B ⊕ A)) (a : A) : Prop :=
  ∃ path : Nat → A, path 0 = a ∧ ∀ n, Sum.inr (path (n + 1)) ∈ (f (path n)).run

/-- `alwaysLoop` has an infinite path: the constant path `path n = a`.
Every step takes `Sum.inr a` from state `a`, so `a → a → a → …`. -/
theorem alwaysLoop_has_infinite_path {A : Type u} (a : A) :
    InfinitePath (alwaysLoop (A := A)) a :=
  ⟨fun _ => a, rfl, fun _ => by simp [alwaysLoop, SetM.run]⟩

/-- `countDown` has **no** infinite path starting from any `n`: the path must
eventually reach `countDown 0 = {Sum.inl ()}`, which provides no `Sum.inr` step.
Proof by induction: at 0 the first step fails; at `n+1` the first step goes to `n`,
and by IH there is no infinite path from `n`. -/
theorem countDown_no_infinite_path_all (n : Nat) : ¬ InfinitePath countDown n := by
  induction n with
  | zero =>
    intro ⟨path, h0, hstep⟩
    have h := hstep 0
    simp [h0, countDown, SetM.run] at h
  | succ n ih =>
    intro ⟨path, h0, hstep⟩
    have hfirst := hstep 0
    -- hfirst : Sum.inr (path 1) ∈ (countDown (n+1)).run = {Sum.inr n}
    simp only [h0, countDown, SetM.run, Set.mem_singleton_iff] at hfirst
    -- hfirst : Sum.inr (path 1) = Sum.inr n, so path 1 = n
    have heq : path 1 = n := Sum.inr.inj hfirst
    -- The shifted path witnesses an infinite path from n
    exact ih ⟨fun k => path (k + 1), heq, fun k => hstep (k + 1)⟩

/-!
### Fixed-point predicate vs divergence

The equation `x >>= f = x` for `f : α → m α` is a *fixed-point condition*, not
evidence of divergence. Divergence in `SetM` is `(iter body a).run = ∅`, which
characterises the absence of terminating paths.

Example of a *terminating* fixed point for SetM: `pure a >>= (fun _ => pure a) = pure a`.
This is a fixed point, but `pure a` has a nonempty run set, so it is not divergent.
-/

/-- The trivial fixed point: `pure a >>= (fun _ => pure a) = pure a`.
This shows that fixed-point equations do NOT imply divergence. -/
theorem option_trivial_fixed_point {A : Type u} (a : A) :
    (pure a : _root_.SetM A) >>= (fun _ => pure a) = pure a := by
  apply Silmaril.Elgot.Nondet.ext
  intro b
  simp [mem_pure_iff]

/-- The iteration of `alwaysLoop` satisfies a fixed-point equation:
`iter alwaysLoop a = alwaysLoop a >>= Sum.elim pure (iter alwaysLoop)`.
(This is just the fixpoint law; the fixed-point here does not give new information
over the empty run set.) -/
theorem iter_alwaysLoop_fixpoint {A : Type u} (a : A) :
    iter (alwaysLoop (A := A)) a =
    alwaysLoop a >>= Sum.elim pure (iter alwaysLoop) :=
  congr_fun (setM_iter_fixpoint alwaysLoop) a

/-- For `iter alwaysLoop`, bind preservation from `setMNonemptyObserver`: the
nonemptiness effect satisfies `eff(iter alwaysLoop a >>= g) ≤ eff(iter alwaysLoop a)`.
Since `(iter alwaysLoop a).run = ∅`, both sides are `False` (the bind of empty is empty). -/
theorem iter_alwaysLoop_bind_effect {A B : Type u}
    (g : PUnit → _root_.SetM B) (a : A) :
    ¬ (iter (alwaysLoop (A := A)) a >>= g).run.Nonempty := by
  intro ⟨b, hb⟩
  obtain ⟨c, hc, _⟩ := mem_bind_iff.mp hb
  rw [iter_alwaysLoop_empty] at hc
  exact hc.elim

/-- The naturality law of Elgot monads applied to `SetM`:
  `(iter f >=> g) = iter (mapReturn f g)`
This shows that the composition of iteration with a continuation `g` is itself an
iteration, with a modified body. This is the key "bind preservation" law for iteration.
-/
theorem setM_iter_naturality {A B C : Type u}
    (f : A → _root_.SetM (B ⊕ A)) (g : B → _root_.SetM C) :
    (iter f >=> g) = Silmaril.Elgot.iter (Silmaril.Elgot.mapReturn f g) :=
  Silmaril.Elgot.Nondet.naturality f g

end

end Silmaril.Effects.Instances

end -- expose
