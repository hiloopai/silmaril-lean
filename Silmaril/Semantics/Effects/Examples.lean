module

public import Silmaril.Semantics.Effects.Thms
public import Mathlib.Data.Set.Functor
import Silmaril.Semantics.ElgotMonads.Thms

/-!
# Effect Observer Examples

Concrete examples of effect and nondeterminism observers, illustrating the
definitions from `Silmaril.Semantics.Effects.Defs` and the theorems from
`Silmaril.Semantics.Effects.Thms`.

## Examples included

1. **SetM exact bind** (`setM_vals_bind_exact`): the pointwise equality proof
   using `Elgot.Nondet.mem_bind_iff`.

2. **SetM as a vals observer** (`setMValsObserver`): the powerset monad with
   `vals x = x.run`. The bind gives exact equality `vals(x >>= f) = ⋃ a ∈ vals x, vals(f a)`,
   making both upper and guarded lower laws hold. The guarded lower bound requires
   `x.run` to be nonempty; when it is, any element of the intersection belongs to
   `(f a).run` for the witness `a`, hence to the bind.

3. **SetM nonemptiness as an effect** (`setMNonemptyObserver`): an `EffectObserver`
   on `SetM` with `E = Prop` (the complete lattice on propositions, with `⊔ = Or`,
   `⊓ = And`, `⨆ = ∃`, `⨅ = ∀`) where `eff x = x.run.Nonempty`.

4. **SumSetM**: a powerset monad over `α ⊕ I` where normal results run the
   continuation and terminal/infinite outcomes propagate. Used to demonstrate
   `ExtendedValsObserver`. The bind is `(⋃ a ∈ normals s, f a) ∪ (Sum.inr '' rights s)`.

5. **SetM as a reachable effect observer** (`setMReachableNonemptyObserver`):
   the reachable-strengthened form of the nonemptiness observer, showing that
   the strengthened lower bound uses only reachable `a ∈ x.run`.
-/

@[expose] public section

namespace Silmaril.Effects.Examples

open Silmaril.Elgot.Nondet (mem_bind_iff mem_pure_iff mem_pure)

universe u

/-! ## SetM: exact bind and vals observer -/

section

/-- The powerset monad `SetM` has an exact bind:
`(x >>= f).run = ⋃ a ∈ x.run, (f a).run`.
This is the defining property of the powerset monad, stated as an equality
of sets using `mem_bind_iff`. -/
theorem setM_vals_bind_exact {α β : Type u}
    (x : _root_.SetM α) (f : α → _root_.SetM β) :
    (x >>= f).run = ⋃ a ∈ x.run, (f a).run := by
  ext b
  simp only [Set.mem_iUnion, exists_prop]
  exact mem_bind_iff

/-- The powerset monad `SetM` is a `ValsObserver` with `vals x = x.run`.

- **union-upper**: exact equality, so `⊆` is trivial.
- **guarded inter-lower**: when `x.run` is nonempty, pick any `a ∈ x.run`;
  an element of the intersection belongs to `(f a).run`, hence to the bind. -/
def setMValsObserver : ValsObserver _root_.SetM where
  vals x := x.run
  union_upper x f := by
    rw [setM_vals_bind_exact]
  inter_lower_nonempty x f hne b hb := by
    obtain ⟨a, ha⟩ := hne
    rw [setM_vals_bind_exact]
    simp only [Set.mem_iUnion, exists_prop]
    exact ⟨a, ha, (Set.mem_iInter₂.mp hb) a ha⟩

/-- The reachable union for SetM is exact: equality holds in both directions. -/
theorem setM_vals_exact {α β : Type u}
    (x : _root_.SetM α) (f : α → _root_.SetM β) :
    (setMValsObserver.vals (x >>= f) : Set β) =
    ⋃ a ∈ (setMValsObserver.vals x : Set α), setMValsObserver.vals (f a) :=
  setM_vals_bind_exact x f

end

/-! ## SetM nonemptiness as an effect observer (Prop-valued) -/

section

/-!
In this example:
- `E = Prop` with the standard `CompleteLattice Prop` instance
  (`⊔ = ∨`, `⊓ = ∧`, `⨆ a, f a = ∃ a, f a`, `⨅ a, f a = ∀ a, f a`, `⊤ = True`, `⊥ = False`).
- `eff x = x.run.Nonempty`: the computation `x` has at least one result.

**join-upper**: `(x >>= f).run.Nonempty → x.run.Nonempty ∨ ∃ a, (f a).run.Nonempty`.
If the bind has a result `b`, then `∃ a ∈ x.run, b ∈ (f a).run`, giving
`x.run.Nonempty` immediately (take the left disjunct).

**meet-lower**: `x.run.Nonempty ∧ ∀ a, (f a).run.Nonempty → (x >>= f).run.Nonempty`.
Take `a ∈ x.run` and `b ∈ (f a).run`; then `b ∈ (x >>= f).run` by `mem_bind_iff`.
-/

/-- Nonemptiness is an `EffectObserver` on `SetM` valued in `Prop`.
This is the smallest nontrivial effect lattice example. -/
def setMNonemptyObserver : EffectObserver _root_.SetM Prop where
  eff x := x.run.Nonempty
  join_upper x f h := by
    -- h : (x >>= f).run.Nonempty; want x.run.Nonempty ∨ ∃ a, (f a).run.Nonempty
    obtain ⟨b, hb⟩ := h
    obtain ⟨a, ha, _⟩ := mem_bind_iff.mp hb
    exact Or.inl ⟨a, ha⟩
  meet_lower x f h := by
    -- h : x.run.Nonempty ∧ ⨅ a, (f a).run.Nonempty; want (x >>= f).run.Nonempty
    obtain ⟨⟨a, ha⟩, hall⟩ := h
    obtain ⟨b, hb⟩ := iInf_le (fun a => (f a).run.Nonempty) a hall
    exact ⟨b, mem_bind_iff.mpr ⟨a, ha, hb⟩⟩

end

/-! ## SetM as a reachable effect observer -/

section

/-- Nonemptiness is a `ReachableEffectObserver` on `SetM` with `vals x = x.run`.

The strengthened lower law: `x.run.Nonempty ∧ (∀ a ∈ x.run, (f a).run.Nonempty) → (x >>= f).run.Nonempty`.
Only continuations at *reachable* values need to be nonempty — not all values in `α`.
This is strictly stronger than the unrestricted `∀ a, (f a).run.Nonempty`. -/
def setMReachableNonemptyObserver : ReachableEffectObserver _root_.SetM Prop where
  eff x := x.run.Nonempty
  vals x := x.run
  reachable_join_upper x f h := by
    obtain ⟨b, hb⟩ := h
    obtain ⟨a, ha, _⟩ := mem_bind_iff.mp hb
    exact Or.inl ⟨a, ha⟩
  reachable_meet_lower x f h := by
    -- h : x.run.Nonempty ∧ ⨅ (a : {a // a ∈ x.run}), (f a.1).run.Nonempty
    obtain ⟨⟨a, ha⟩, hall⟩ := h
    obtain ⟨b, hb⟩ :=
      iInf_le (fun a : {a // a ∈ x.run} => (f a.1).run.Nonempty) ⟨a, ha⟩ hall
    exact ⟨b, mem_bind_iff.mpr ⟨a, ha, hb⟩⟩

/-- The reachable observer yields the ordinary observer by index restriction
(established by `reachable_join_upper_implies_join_upper` and
`reachable_meet_lower_implies_meet_lower`). -/
theorem setM_reachable_gives_ordinary_eff :
    setMReachableNonemptyObserver.toEffectObserver.eff (α := Nat) =
    setMNonemptyObserver.eff (α := Nat) :=
  rfl

end

/-! ## SumSetM: powerset monad with terminal outcomes -/

section

/-!
`SumSetM I α = Set (α ⊕ I)` is the **sum-set monad**: computations that produce
normal results `Sum.inl a : α ⊕ I` (which run the continuation) and terminal or
infinite outcomes `Sum.inr i : α ⊕ I` (which propagate unchanged through bind).

**Bind**: `s >>= f = (⋃ a ∈ normals s, f a) ∪ (Sum.inr '' rights s)`
where `normals s = {a | Sum.inl a ∈ s}` and `rights s = {i | Sum.inr i ∈ s}`.

**extVals**: the identity — `extVals (s : SumSetM I α) = s`.

The token type `I` distinguishes terminal outcomes from normal results;
it does not represent actual infinite traces but marks non-continuing outcomes.

**Monad level**: `SumSetM I` has `Pure` and `Bind` instances and satisfies the monad laws
(proved below as `SumSetM.pure_bind`, `SumSetM.bind_pure`, `SumSetM.bind_assoc`), so it
could carry a `LawfulMonad` instance.  However, the existing `ExceptT I SetM` already
provides a lawful Elgot monad with the same semantics under the isomorphism
`Except I α ≃ α ⊕ I` (see `resultSum` in `Calco2019.Examples.Exceptions`).  For
production use, prefer `ExceptT I SetM`.  `SumSetM` is kept here as a lightweight,
self-contained illustration of the extended observer.
-/

/-- The sum-set monad: sets of normal or terminal outcomes. -/
abbrev SumSetM (I : Type u) (α : Type u) : Type u := Set (α ⊕ I)

namespace SumSetM

variable {I : Type u}

/-- Normal results of a SumSetM computation: inputs to continuations. -/
def normals {α : Type u} (s : SumSetM I α) : Set α := {a | Sum.inl a ∈ s}

/-- Terminal/infinite outcomes of a SumSetM computation. -/
def rights {α : Type u} (s : SumSetM I α) : Set I := {i | Sum.inr i ∈ s}

instance : Pure (SumSetM I) where
  pure a := {Sum.inl a}

/-- Bind propagates normal results through continuations and preserves
terminal/infinite outcomes unchanged. -/
instance : Bind (SumSetM I) where
  bind s f := (⋃ a ∈ s.normals, f a) ∪ (Sum.inr '' s.rights)

@[simp] theorem mem_pure_iff' {α : Type u} {a : α} {b : α ⊕ I} :
    b ∈ (pure a : SumSetM I α) ↔ b = Sum.inl a :=
  Set.mem_singleton_iff

@[simp] theorem mem_bind_iff' {α β : Type u} {s : SumSetM I α} {f : α → SumSetM I β}
    {b : β ⊕ I} :
    b ∈ (s >>= f) ↔
      (∃ a ∈ s.normals, b ∈ f a) ∨ (∃ i ∈ s.rights, b = Sum.inr i) := by
  change b ∈ (⋃ a ∈ s.normals, f a) ∪ (Sum.inr '' s.rights) ↔ _
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_image, exists_prop, normals, rights,
             Set.mem_ofPred_eq]
  constructor
  · rintro (⟨a, ha, hb⟩ | ⟨i, hi, rfl⟩)
    · exact Or.inl ⟨a, ha, hb⟩
    · exact Or.inr ⟨i, hi, rfl⟩
  · rintro (⟨a, ha, hb⟩ | ⟨i, hi, rfl⟩)
    · exact Or.inl ⟨a, ha, hb⟩
    · exact Or.inr ⟨i, hi, rfl⟩

/-- Normal support of a bind: normals come from normals of continuations at reachable normals. -/
theorem normals_bind {α β : Type u} (s : SumSetM I α) (f : α → SumSetM I β) :
    (s >>= f).normals = ⋃ a ∈ s.normals, (f a).normals := by
  ext b
  simp only [normals, Set.mem_ofPred_eq, mem_bind_iff', Set.mem_iUnion, exists_prop]
  constructor
  · rintro (⟨a, ha, hb⟩ | ⟨_, _, h⟩)
    · exact ⟨a, ha, hb⟩
    · exact absurd h Sum.inl_ne_inr
  · rintro ⟨a, ha, hb⟩
    exact Or.inl ⟨a, ha, hb⟩

/-- Rights of a bind: rights come from rights of `s` and rights of reachable continuations. -/
theorem rights_bind {α β : Type u} (s : SumSetM I α) (f : α → SumSetM I β) :
    (s >>= f).rights = s.rights ∪ ⋃ a ∈ s.normals, (f a).rights := by
  ext i
  simp only [rights, Set.mem_ofPred_eq, mem_bind_iff', Set.mem_union, Set.mem_iUnion, exists_prop]
  constructor
  · rintro (⟨a, ha, hb⟩ | ⟨j, hj, h⟩)
    · exact Or.inr ⟨a, ha, hb⟩
    · exact Or.inl (Sum.inr.inj h ▸ hj)
  · rintro (hi | ⟨a, ha, hb⟩)
    · exact Or.inr ⟨i, hi, rfl⟩
    · exact Or.inl ⟨a, ha, hb⟩

/-- Persistent rights: a right that is in `s` is also in `s >>= f`. -/
theorem rights_persistent {α β : Type u} (s : SumSetM I α) (f : α → SumSetM I β) :
    s.rights ⊆ (s >>= f).rights := by
  rw [rights_bind]
  exact Set.subset_union_left

/-! ### Monad law proofs (bind-level) -/

/-- `pure a >>= f = f a` -/
theorem pure_bind {α β : Type u} (a : α) (f : α → SumSetM I β) :
    (pure a : SumSetM I α) >>= f = f a := by
  change (⋃ a' ∈ ({Sum.inl a} : SumSetM I α).normals, f a') ∪ Sum.inr '' ({Sum.inl a} : SumSetM I α).rights = f a
  simp [normals, rights, Set.biUnion_singleton]

/-- `s >>= pure = s` -/
theorem bind_pure {α : Type u} (s : SumSetM I α) :
    s >>= (pure (f := SumSetM I)) = s := by
  change (⋃ a ∈ s.normals, ({Sum.inl a} : SumSetM I α)) ∪ Sum.inr '' s.rights = s
  ext e
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_image, exists_prop,
             Set.mem_singleton_iff, normals, rights, Set.mem_ofPred_eq]
  constructor
  · rintro (⟨a, ha, rfl⟩ | ⟨i, hi, rfl⟩) <;> assumption
  · intro he
    cases e with
    | inl a => exact Or.inl ⟨a, he, rfl⟩
    | inr i => exact Or.inr ⟨i, he, rfl⟩

/-- `(s >>= f) >>= g = s >>= (fun a => f a >>= g)` -/
theorem bind_assoc {α β γ : Type u} (s : SumSetM I α)
    (f : α → SumSetM I β) (g : β → SumSetM I γ) :
    (s >>= f) >>= g = s >>= (fun a => f a >>= g) := by
  ext e
  constructor
  · intro he
    rw [mem_bind_iff'] at he
    rcases he with ⟨b, hb, he⟩ | ⟨i, hi, rfl⟩
    · -- b ∈ normals (s >>= f): expand via normals_bind
      rw [normals_bind] at hb
      obtain ⟨a, ha, hba⟩ := Set.mem_iUnion₂.mp hb
      rw [mem_bind_iff']
      exact Or.inl ⟨a, ha, by rw [mem_bind_iff']; exact Or.inl ⟨b, hba, he⟩⟩
    · -- i ∈ rights (s >>= f): expand via rights_bind
      rw [rights_bind] at hi
      rw [mem_bind_iff']
      rcases hi with hi | hi
      · exact Or.inr ⟨i, hi, rfl⟩
      · obtain ⟨a, ha, hia⟩ := Set.mem_iUnion₂.mp hi
        exact Or.inl ⟨a, ha, by rw [mem_bind_iff']; exact Or.inr ⟨i, hia, rfl⟩⟩
  · intro he
    rw [mem_bind_iff'] at he
    rcases he with ⟨a, ha, he⟩ | ⟨i, hi, rfl⟩
    · rw [mem_bind_iff'] at he
      rcases he with ⟨b, hb, he⟩ | ⟨i, hi, rfl⟩
      · rw [mem_bind_iff']
        exact Or.inl ⟨b, by rw [normals_bind]; exact Set.mem_iUnion₂.mpr ⟨a, ha, hb⟩, he⟩
      · rw [mem_bind_iff']
        exact Or.inr ⟨i, by rw [rights_bind]; exact Or.inr (Set.mem_iUnion₂.mpr ⟨a, ha, hi⟩), rfl⟩
    · rw [mem_bind_iff']
      exact Or.inr ⟨i, by rw [rights_bind]; exact Or.inl hi, rfl⟩

end SumSetM

end

/-! ## SumSetM as an extended vals observer -/

section

open SumSetM in
/-- `SumSetM I` is an `ExtendedValsObserver` with `extVals s = s` (identity).

- `finiteSupport s = s.normals`: values feeding into continuations.
- `persistentRights s = s.rights`: terminal/infinite outcomes.
- **extended-union-upper**: by definition of bind, `s >>= f` is exactly
  `(⋃ a ∈ normals s, f a) ∪ Sum.inr '' rights s`, so ⊆ holds trivially.
- **persistence**: `Sum.inr i ∈ s → Sum.inr i ∈ s >>= f` by `rights_persistent`. -/
def sumSetMExtendedValsObserver (I : Type u) :
    ExtendedValsObserver (SumSetM I) I where
  extVals s := s
  extended_union_upper x f b hb := by
    simp only [Set.mem_ofPred_eq] at hb ⊢
    rw [SumSetM.mem_bind_iff'] at hb
    simp only [Set.mem_union, Set.mem_iUnion, exists_prop, Set.mem_image,
               SumSetM.normals, SumSetM.rights, Set.mem_ofPred_eq]
    rcases hb with ⟨a, ha, hba⟩ | ⟨i, hi, rfl⟩
    · exact Or.inl ⟨a, ha, hba⟩
    · exact Or.inr ⟨i, hi, rfl⟩
  persistence x f i hi := by
    rw [SumSetM.mem_bind_iff']
    simp only [SumSetM.normals, SumSetM.rights, Set.mem_ofPred_eq]
    exact Or.inr ⟨i, hi, rfl⟩

/-- The finite support of `s` equals `s.normals`. -/
theorem sumSetMFiniteSupport_eq_normals {I α : Type u} (s : SumSetM I α) :
    (sumSetMExtendedValsObserver I).toExtendedValsMap.finiteSupport s = s.normals :=
  rfl

/-- The persistent rights of `s` equal `s.rights`. -/
theorem sumSetMPersistentRights_eq_rights {I α : Type u} (s : SumSetM I α) :
    (sumSetMExtendedValsObserver I).toExtendedValsMap.persistentRights s = s.rights :=
  rfl

/-- When a SumSetM computation has no normal results (`normals s = ∅`), the
extended union-upper law gives `extVals(s >>= f) ⊆ Sum.inr '' rights s`.
Only persistent rights survive; no new normal results appear. -/
theorem sumSetM_no_normals_upper {I α β : Type u}
    (s : SumSetM I α) (f : α → SumSetM I β)
    (h : s.normals = ∅) :
    s >>= f ⊆ Sum.inr '' s.rights := by
  intro b hb
  rw [SumSetM.mem_bind_iff'] at hb
  rcases hb with ⟨a, ha, _⟩ | ⟨i, hi, rfl⟩
  · rw [h] at ha; simp at ha
  · exact ⟨i, hi, rfl⟩

open SumSetM in
/-- `SumSetM I` satisfies the **extended guarded intersection-lower law**:
when `normals s` is nonempty, `(⋂ a ∈ normals s, f a) ∪ Sum.inr '' rights s ⊆ s >>= f`.

Proof: pick any `a₀ ∈ normals s`. An element of the intersection belongs to `f a₀`
(via `Set.biInter_subset_of_mem`), hence (via `a₀`) to the bind's normal results.
Rights propagate by definition. -/
def sumSetMExtendedInterLowerObserver (I : Type u) :
    ExtendedInterLowerObserver (SumSetM I) I where
  extVals s := s
  extended_inter_lower x f hne b hb := by
    obtain ⟨a₀, ha₀⟩ := hne
    rw [SumSetM.mem_bind_iff']
    simp only [SumSetM.normals, SumSetM.rights, Set.mem_ofPred_eq]
    rcases hb with hb | hb
    · -- b ∈ ⋂ a ∈ {a | Sum.inl a ∈ x}, extVals(f a): pick a₀
      exact Or.inl ⟨a₀, ha₀, Set.biInter_subset_of_mem ha₀ hb⟩
    · -- b ∈ Sum.inr '' {i | Sum.inr i ∈ x}
      rw [Set.mem_image] at hb
      obtain ⟨i, hi, rfl⟩ := hb
      exact Or.inr ⟨i, hi, rfl⟩

/-- Bundle: `SumSetM I` satisfies all four extended laws (`FullExtendedValsObserver`).
The two persistent-rights law comes from `ExtendedValsObserver` (persistence field),
the guarded intersection-lower comes from `ExtendedInterLowerObserver`. -/
def sumSetMFullExtendedValsObserver (I : Type u) :
    FullExtendedValsObserver (SumSetM I) I where
  extVals s := s
  extended_union_upper := (sumSetMExtendedValsObserver I).extended_union_upper
  persistence := (sumSetMExtendedValsObserver I).persistence
  extended_inter_lower := (sumSetMExtendedInterLowerObserver I).extended_inter_lower

/-- The stronger rights lower bound for `SumSetM I`:
  `rights s ∪ ⋂ a ∈ normals s, rights(f a) ⊆ rights(s >>= f)` when `normals s` nonempty.
Proved by `extended_inter_lower_rights_projection` applied to `sumSetMFullExtendedValsObserver`. -/
theorem sumSetM_rights_lower {I α β : Type u}
    (s : SumSetM I α) (f : α → SumSetM I β)
    (hne : s.normals.Nonempty) :
    s.rights ∪ ⋂ a ∈ s.normals, (f a).rights ⊆ (s >>= f).rights :=
  Silmaril.Effects.extended_inter_lower_rights_projection
    (sumSetMFullExtendedValsObserver I).toExtendedInterLowerObserver s f hne

end

end Silmaril.Effects.Examples

end -- expose
