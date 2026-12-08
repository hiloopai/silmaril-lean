module

public import Silmaril.Semantics.Effects.Defs

/-!
# Reachability Effect System

The **reachability effect** of a computation `x : m α` with terminal outcomes in `I`
is the set of terminal/infinite outcome tokens that are reachable:
  `eff x = {i | Sum.inr i ∈ extVals x} = ExtendedValsMap.persistentRights obs x`

This gives `E = Set I` as the effect lattice (complete lattice under `⊆`, with
`⊔ = ∪`, `⊓ = ∩`, `⨆ = ⋃`, `⨅ = ⋂`, `⊥ = ∅`, `⊤ = Set.univ`).

## Derived laws from the extended observer

### Join-upper (from `extended_union_upper`)
  `eff(x >>= f) ⊆ eff x ∪ ⋃ a ∈ finiteSupport x, eff(f a)`

This is a **reachability-restricted** join-upper: the supremum ranges only over
`a ∈ finiteSupport x` (normal results), not over all `a : α`. The restriction is
*strictly sharper* than the unrestricted bound `eff x ∪ ⋃ a : α, eff(f a)`, and
follows directly from the extended union-upper law.

### Persistence-based lower (from `persistence`)
  `eff x ⊆ eff(x >>= f)`

This is *stronger* than the meet-lower law `eff x ∩ ⋂ a, eff(f a) ⊆ eff(x >>= f)`:
any terminal outcome reachable in `x` is reachable in `x >>= f` regardless of the
continuation. The meet-lower follows from persistence by `inf_le_left`.

Together: `eff x ⊆ eff(x >>= f) ⊆ eff x ∪ ⋃ a ∈ finiteSupport x, eff(f a)`.

### Exact reachability (from `ExactExtendedValsObserver`)
When the extended bind is exact (see `ExactExtendedValsObserver`), we get the
equality:
  `eff(x >>= f) = eff x ∪ ⋃ a ∈ finiteSupport x, eff(f a)`

The `SumSetM I` monad from `Examples.lean` has an exact extended bind.
-/

@[expose] public section

namespace Silmaril.Effects.Reachability

universe u v w

section

variable {m : Type u → Type u} {I : Type u}

/-! ## Observer map and derived effect -/

/-- The **reachability effect map**: measures reachable terminal/infinite outcome tokens.
This takes an `ExtendedValsMap` and produces an `EffectMap` into `Set I`. -/
def reachabilityEffMap (obs : ExtendedValsMap m I) : EffectMap m (Set I) where
  eff x := {i | Sum.inr i ∈ obs.extVals x}

/-- The reachability effect equals the persistent rights. -/
theorem reachabilityEffMap_eq_persistentRights (obs : ExtendedValsMap m I)
    {α : Type u} (x : m α) :
    (reachabilityEffMap obs).eff x = obs.persistentRights x :=
  rfl

end

section

variable {m : Type u → Type u} {I : Type u} [Bind m]

/-! ## Join-upper (reachability-restricted) from extended_union_upper -/

/-- From the extended union-upper law, the reachability effect satisfies a
*reachability-restricted* join-upper:
  `eff(x >>= f) ⊆ eff x ∪ ⋃ a ∈ finiteSupport x, eff(f a)`

The index set `finiteSupport x` (normal results of `x`) is strictly smaller
than all of `α`, making this sharper than the unrestricted bound. -/
theorem reachability_join_upper
    (obs : ExtendedUnionUpperObserver m I)
    {α β : Type u} (x : m α) (f : α → m β) :
    {i : I | Sum.inr i ∈ obs.extVals (x >>= f)} ⊆
      {i | Sum.inr i ∈ obs.extVals x} ∪
      ⋃ a ∈ {a | Sum.inl a ∈ obs.extVals x}, {i | Sum.inr i ∈ obs.extVals (f a)} := by
  intro i hi
  -- hi : Sum.inr i ∈ obs.extVals (x >>= f)
  -- Use extended_union_upper to place it in the right half
  have hup := obs.extended_union_upper x f hi
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq,
             exists_prop] at hup
  rcases hup with ⟨a, ha, hb⟩ | ⟨j, hj, heq⟩
  · -- a ∈ finiteSupport x and Sum.inr i ∈ extVals(f a)
    right
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    exact ⟨a, ha, hb⟩
  · -- i ∈ persistentRights x
    left
    exact Sum.inr.inj heq ▸ hj

/-- The reachability-restricted join-upper implies the unrestricted join-upper:
the index set `finiteSupport x ⊆ α`, so `⋃ a ∈ finiteSupport x, eff(f a) ⊆ ⋃ a : α, eff(f a)`. -/
theorem reachability_join_upper_implies_unrestricted
    (obs : ExtendedUnionUpperObserver m I)
    {α β : Type u} (x : m α) (f : α → m β) :
    {i : I | Sum.inr i ∈ obs.extVals (x >>= f)} ⊆
      {i | Sum.inr i ∈ obs.extVals x} ∪ ⋃ a : α, {i | Sum.inr i ∈ obs.extVals (f a)} := by
  calc {i | Sum.inr i ∈ obs.extVals (x >>= f)}
      ⊆ {i | Sum.inr i ∈ obs.extVals x} ∪
        ⋃ a ∈ {a | Sum.inl a ∈ obs.extVals x}, {i | Sum.inr i ∈ obs.extVals (f a)} :=
        reachability_join_upper obs x f
    _ ⊆ {i | Sum.inr i ∈ obs.extVals x} ∪ ⋃ a : α, {i | Sum.inr i ∈ obs.extVals (f a)} := by
        apply Set.union_subset_union_right
        apply Set.iUnion₂_subset
        intro a _
        exact Set.subset_iUnion (fun a => {i : I | Sum.inr i ∈ obs.extVals (f a)}) a

/-! ## Persistence-based lower (from `persistence`) -/

/-- From the persistence law, the reachability effect is monotone under bind:
  `eff x ⊆ eff(x >>= f)`

This is *strictly stronger* than the meet-lower law. It says any terminal outcome
reachable in `x` remains reachable in `x >>= f`, for any continuation `f`. -/
theorem reachability_persistence_lower
    (obs : PersistenceObserver m I)
    {α β : Type u} (x : m α) (f : α → m β) :
    {i : I | Sum.inr i ∈ obs.extVals x} ⊆ {i | Sum.inr i ∈ obs.extVals (x >>= f)} := by
  intro i hi
  exact obs.persistence x f i hi

/-- Persistence implies the meet-lower law:
  `eff x ∩ ⋂ a, eff(f a) ⊆ eff(x >>= f)`
(Since `eff x ∩ ... ⊆ eff x ⊆ eff(x >>= f)` by persistence.) -/
theorem reachability_meet_lower_from_persistence
    (obs : PersistenceObserver m I)
    {α β : Type u} (x : m α) (f : α → m β) :
    {i : I | Sum.inr i ∈ obs.extVals x} ∩ ⋂ a, {i | Sum.inr i ∈ obs.extVals (f a)} ⊆
      {i | Sum.inr i ∈ obs.extVals (x >>= f)} :=
  Set.Subset.trans Set.inter_subset_left (reachability_persistence_lower obs x f)

/-! ## Full effect observer -/

/-- An `ExtendedValsObserver` induces a full `EffectObserver` valued in `Set I`.

The `join_upper` law follows from `extended_union_upper` (via
`reachability_join_upper_implies_unrestricted`), and the `meet_lower` law follows
from `persistence` (via `reachability_meet_lower_from_persistence`). -/
def extendedValsObserver_toEffectObserver
    (obs : ExtendedValsObserver m I) :
    EffectObserver m (Set I) where
  eff x := {i | Sum.inr i ∈ obs.extVals x}
  join_upper x f :=
    reachability_join_upper_implies_unrestricted obs.toExtendedUnionUpperObserver x f
  meet_lower x f :=
    reachability_meet_lower_from_persistence obs.toPersistenceObserver x f

/-- An `ExtendedValsObserver` induces a `ReachableEffectObserver` valued in `Set I`,
where the join-upper ranges over `finiteSupport x` only. -/
def extendedValsObserver_toReachableEffectObserver
    (obs : ExtendedValsObserver m I) :
    ReachableEffectObserver m (Set I) where
  eff x := {i | Sum.inr i ∈ obs.extVals x}
  vals x := {a | Sum.inl a ∈ obs.extVals x}
  reachable_join_upper x f := by
    -- reachability_join_upper gives ⋃ a ∈ S, f a; the field expects ⨆ (a : {a // a ∈ S}), f a.
    -- For Set I these are equal; bridge via membership unfolding.
    intro i hi
    have h := reachability_join_upper obs.toExtendedUnionUpperObserver x f hi
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] at h
    simp only [Set.mem_union, Set.iSup_eq_iUnion, Set.mem_iUnion,
               Subtype.exists, Set.mem_ofPred_eq, exists_prop]
    rcases h with h | ⟨a, ha, hb⟩
    · exact Or.inl h
    · exact Or.inr ⟨a, ha, hb⟩
  reachable_meet_lower x f :=
    Set.Subset.trans Set.inter_subset_left (reachability_persistence_lower obs.toPersistenceObserver x f)

end

/-! ## Exact extended bind -/

section

variable {m : Type u → Type u} {I : Type u} [Bind m]

/-- An **exact extended vals observer**: the extended bind is exact (equality).
For `SumSetM I`, the bind gives exact equality by definition. -/
structure ExactExtendedValsObserver (m : Type u → Type u) (I : Type u) [Bind m]
    extends ExtendedValsObserver m I where
  exact_extended : ∀ {α β : Type u} (x : m α) (f : α → m β),
    extVals (x >>= f) =
      (⋃ a ∈ {a | Sum.inl a ∈ extVals x}, extVals (f a)) ∪
      (Sum.inr '' {i | Sum.inr i ∈ extVals x})

/-- From an exact extended bind, the reachability effect satisfies exact equality:
  `eff(x >>= f) = eff x ∪ ⋃ a ∈ finiteSupport x, eff(f a)` -/
theorem reachability_exact_union
    (obs : ExactExtendedValsObserver m I)
    {α β : Type u} (x : m α) (f : α → m β) :
    {i : I | Sum.inr i ∈ obs.extVals (x >>= f)} =
      {i | Sum.inr i ∈ obs.extVals x} ∪
      ⋃ a ∈ {a | Sum.inl a ∈ obs.extVals x}, {i | Sum.inr i ∈ obs.extVals (f a)} := by
  ext i
  simp only [obs.exact_extended x f, Set.mem_union, Set.mem_iUnion, Set.mem_image,
             Set.mem_ofPred_eq, exists_prop]
  constructor
  · rintro (⟨a, ha, hb⟩ | ⟨j, hj, heq⟩)
    · exact Or.inr ⟨a, ha, hb⟩
    · exact Or.inl (Sum.inr.inj heq ▸ hj)
  · rintro (hi | ⟨a, ha, hb⟩)
    · exact Or.inr ⟨i, hi, rfl⟩
    · exact Or.inl ⟨a, ha, hb⟩

/-- The exact reachability union implies the reachability join-upper. -/
theorem reachability_exact_gives_join_upper
    (obs : ExactExtendedValsObserver m I)
    {α β : Type u} (x : m α) (f : α → m β) :
    {i : I | Sum.inr i ∈ obs.extVals (x >>= f)} ⊆
      {i | Sum.inr i ∈ obs.extVals x} ∪
      ⋃ a ∈ {a | Sum.inl a ∈ obs.extVals x}, {i | Sum.inr i ∈ obs.extVals (f a)} :=
  (reachability_exact_union obs x f).le

/-- The exact reachability union implies the reachability meet-lower (via persistence,
or directly from equality). -/
theorem reachability_exact_gives_persistence_lower
    (obs : ExactExtendedValsObserver m I)
    {α β : Type u} (x : m α) (f : α → m β) :
    {i : I | Sum.inr i ∈ obs.extVals x} ⊆ {i | Sum.inr i ∈ obs.extVals (x >>= f)} := by
  rw [reachability_exact_union obs x f]
  exact Set.subset_union_left

end

end Silmaril.Effects.Reachability

end -- expose
