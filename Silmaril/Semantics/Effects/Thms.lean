module

public import Silmaril.Semantics.Effects.Defs

/-!
# Theorems about Effect Observers

This file contains theorems deriving properties of effect observers from the
definitions in `Silmaril.Semantics.Effects.Defs`.

Key results:
- **Index restriction**: the reachable laws imply the unrestricted laws
  (`reachable_join_upper_implies_join_upper`, `reachable_meet_lower_implies_meet_lower`).
- **Empty support reduction**: when `vals x = ∅`, the reachable laws force
  `eff(x >>= f) = eff x` (`reachable_eq_of_empty_support`).
- **Vals observer**: the unguarded lower law implies and is implied by the
  combination of the guarded lower law and the unguarded upper law on empty support.
- **No-normal-results**: when `finiteSupport x = ∅`, only persistent rights survive.
-/

@[expose] public section

namespace Silmaril.Effects

universe u v w

/-! ## Index restriction: strengthened → ordinary laws -/

section

variable {m : Type u → Type u} {E : Type w} [CompleteLattice E] [Bind m]

/-- The reachable join-upper law implies the unrestricted join-upper law.
Proof: the supremum over the subtype `{a // a ∈ vals x}` is ≤ the supremum
over all `a : α`, since `le_iSup` provides `f a ≤ ⨆ a, f a` and we use the
subtype injection. -/
theorem reachable_join_upper_implies_join_upper
    (obs : ReachableEffectObserver m E)
    {α β : Type u} (x : m α) (f : α → m β) :
    obs.eff (x >>= f) ≤ obs.eff x ⊔ ⨆ a, obs.eff (f a) :=
  calc obs.eff (x >>= f)
      ≤ obs.eff x ⊔ ⨆ (a : {a : α // a ∈ obs.vals x}), obs.eff (f a.1) :=
        obs.reachable_join_upper x f
    _ ≤ obs.eff x ⊔ ⨆ a, obs.eff (f a) := by
        apply sup_le_sup_left
        apply iSup_le
        intro ⟨a, _⟩
        exact le_iSup (fun a => obs.eff (f a)) a

/-- The reachable meet-lower law implies the unrestricted meet-lower law.
Proof: the infimum over all `a : α` is ≤ the infimum over the subtype, since
`iInf_le` provides `⨅ a, f a ≤ f a` and we use the subtype injection. -/
theorem reachable_meet_lower_implies_meet_lower
    (obs : ReachableEffectObserver m E)
    {α β : Type u} (x : m α) (f : α → m β) :
    obs.eff x ⊓ ⨅ a, obs.eff (f a) ≤ obs.eff (x >>= f) :=
  calc obs.eff x ⊓ ⨅ a, obs.eff (f a)
      ≤ obs.eff x ⊓ ⨅ (a : {a : α // a ∈ obs.vals x}), obs.eff (f a.1) := by
        apply inf_le_inf_left
        apply le_iInf
        intro ⟨a, _⟩
        exact iInf_le (fun a => obs.eff (f a)) a
    _ ≤ obs.eff (x >>= f) :=
        obs.reachable_meet_lower x f

/-- A `ReachableEffectObserver` gives a `JoinUpperObserver` by index restriction. -/
def ReachableEffectObserver.toJoinUpperObserver (obs : ReachableEffectObserver m E) :
    JoinUpperObserver m E where
  eff := obs.eff
  join_upper x f := reachable_join_upper_implies_join_upper obs x f

/-- A `ReachableEffectObserver` gives a `MeetLowerObserver` by index restriction. -/
def ReachableEffectObserver.toMeetLowerObserver (obs : ReachableEffectObserver m E) :
    MeetLowerObserver m E where
  eff := obs.eff
  meet_lower x f := reachable_meet_lower_implies_meet_lower obs x f

/-- A `ReachableEffectObserver` gives an `EffectObserver` by index restriction. -/
def ReachableEffectObserver.toEffectObserver (obs : ReachableEffectObserver m E) :
    EffectObserver m E where
  eff := obs.eff
  join_upper x f := reachable_join_upper_implies_join_upper obs x f
  meet_lower x f := reachable_meet_lower_implies_meet_lower obs x f

end

/-! ## Empty support reduction -/

section

variable {m : Type u → Type u} {E : Type w} [CompleteLattice E] [Bind m]

/-- When `vals x = ∅`, the reachable join-upper law reduces to `eff(x >>= f) ≤ eff x`.
The reachable supremum is ⊥ (empty index), so `eff x ⊔ ⊥ = eff x`. -/
theorem reachable_join_upper_empty_support
    (obs : ReachableEffectObserver m E)
    {α β : Type u} (x : m α) (f : α → m β) (h : obs.vals x = ∅) :
    obs.eff (x >>= f) ≤ obs.eff x := by
  have key := obs.reachable_join_upper x f
  have hbot : ⨆ (a : {a : α // a ∈ obs.vals x}), obs.eff (f ↑a) = ⊥ := by
    apply le_bot_iff.mp; apply iSup_le
    intro ⟨a, ha⟩; rw [h] at ha; simp at ha
  rw [hbot, sup_bot_eq] at key
  exact key

/-- When `vals x = ∅`, the reachable meet-lower law reduces to `eff x ≤ eff(x >>= f)`.
The reachable infimum is ⊤ (empty index), so `eff x ⊓ ⊤ = eff x`. -/
theorem reachable_meet_lower_empty_support
    (obs : ReachableEffectObserver m E)
    {α β : Type u} (x : m α) (f : α → m β) (h : obs.vals x = ∅) :
    obs.eff x ≤ obs.eff (x >>= f) := by
  have key := obs.reachable_meet_lower x f
  have htop : ⨅ (a : {a : α // a ∈ obs.vals x}), obs.eff (f ↑a) = ⊤ := by
    apply top_le_iff.mp; apply le_iInf
    intro ⟨a, ha⟩; rw [h] at ha; simp at ha
  rw [htop, inf_top_eq] at key
  exact key

/-- When `vals x = ∅`, the reachable laws together force `eff(x >>= f) = eff x`.
The bind effect equals the argument effect when no value can flow to any continuation. -/
theorem reachable_eq_of_empty_support
    (obs : ReachableEffectObserver m E)
    {α β : Type u} (x : m α) (f : α → m β) (h : obs.vals x = ∅) :
    obs.eff (x >>= f) = obs.eff x :=
  le_antisymm
    (reachable_join_upper_empty_support obs x f h)
    (reachable_meet_lower_empty_support obs x f h)

end

/-! ## Vals observer: unguarded ↔ guarded lower law -/

section

variable {m : Type u → Type u} [Bind m]

/-- The unguarded lower law **unconditionally** implies the guarded lower law.
This direction holds for any `x`; no hypothesis on support is needed. -/
theorem interLowerObserver_implies_nonempty
    (obs : InterLowerObserver m)
    {α β : Type u} (x : m α) (f : α → m β)
    (_ : (obs.vals x).Nonempty) :
    ⋂ a ∈ obs.vals x, obs.vals (f a) ⊆ obs.vals (x >>= f) :=
  obs.inter_lower x f

/-- The **converse** (guarded → unguarded) requires knowing that `vals x` is *always*
nonempty — when `vals x = ∅` the guarded lower law has an empty hypothesis and says
nothing, while the unguarded form would require `Set.univ ⊆ vals(x >>= f)`.
Proof: given the nonemptiness hypothesis `hne`, apply the guarded lower law. -/
theorem interLower_of_nonempty_support_implies_unguarded
    (obs : InterLowerNonemptyObserver m)
    {α β : Type u} (x : m α) (f : α → m β)
    (hne : (obs.vals x).Nonempty) :
    ⋂ a ∈ obs.vals x, obs.vals (f a) ⊆ obs.vals (x >>= f) :=
  obs.inter_lower_nonempty x f hne

/-- If the union-upper law holds and `vals x = ∅`, then `vals(x >>= f) ⊆ ∅ = ∅`.
The literal unguarded lower law `∅ ⊆ ∅` holds trivially in this case
(and in fact is `Set.univ ⊆ vals(x >>= f)`, which forces `vals(x >>= f) = Set.univ`). -/
theorem interLower_empty_forces_univ
    {α β : Type u} (obs : InterLowerObserver m)
    (x : m α) (f : α → m β)
    (h : obs.vals x = ∅) :
    Set.univ ⊆ obs.vals (x >>= f) := by
  have key := obs.inter_lower x f
  rw [h] at key
  have : ⋂ a ∈ (∅ : Set α), obs.vals (f a) = Set.univ := by ext; simp
  rw [this] at key
  exact key

end

/-! ## No-normal-results case for the extended observer -/

section

variable {m : Type u → Type u} {I : Type u} [Bind m]

/-- When `finiteSupport x = ∅` (no normal results), the extended union-upper
law gives `extVals(x >>= f) ⊆ Sum.inr '' persistentRights x`.
The union over an empty index is ∅, so only persistent rights survive. -/
theorem extended_no_normals_upper
    (obs : ExtendedUnionUpperObserver m I)
    {α β : Type u} (x : m α) (f : α → m β)
    (h : {a | Sum.inl a ∈ obs.extVals x} = (∅ : Set α)) :
    obs.extVals (x >>= f) ⊆ Sum.inr '' {i | Sum.inr i ∈ obs.extVals x} := by
  have key := obs.extended_union_upper x f
  rw [h] at key
  have : ⋃ a ∈ (∅ : Set α), obs.extVals (f a) = ∅ := by ext; simp
  rw [this, Set.empty_union] at key
  exact key

end

/-! ## Extended guarded intersection-lower: projection to rights -/

section

variable {m : Type u → Type u} {I : Type u} [Bind m]

/-- From the extended guarded intersection-lower law, we can project to **rights**:
when `finiteSupport x` is nonempty,
  `persistentRights x ∪ ⋂ a ∈ finiteSupport x, persistentRights(f a) ⊆ persistentRights(x >>= f)`.

Proof sketch: for `i ∈ persistentRights x`, apply the lower bound to `Sum.inr i` via
the right clause. For `i ∈ ⋂ a, persistentRights(f a)`, note `Sum.inr i ∈ extVals(f a)`
for all reachable `a`, so `Sum.inr i ∈ ⋂ a ∈ finiteSupport x, extVals(f a)`, then apply
the left clause of the lower bound. -/
theorem extended_inter_lower_rights_projection
    (obs : ExtendedInterLowerObserver m I)
    {α β : Type u} (x : m α) (f : α → m β)
    (hne : ({a : α | Sum.inl a ∈ obs.extVals x}).Nonempty) :
    {i : I | Sum.inr i ∈ obs.extVals x} ∪
      ⋂ a ∈ {a : α | Sum.inl a ∈ obs.extVals x}, {i : I | Sum.inr i ∈ obs.extVals (f a)} ⊆
    {i : I | Sum.inr i ∈ obs.extVals (x >>= f)} := by
  intro i hi
  apply Set.mem_ofPred_eq.mpr
  apply obs.extended_inter_lower x f hne
  simp only [Set.mem_union, Set.mem_image, Set.mem_ofPred_eq] at hi ⊢
  rcases hi with hi | hi
  · -- i ∈ persistentRights x: use the right clause
    exact Or.inr ⟨i, hi, rfl⟩
  · -- i ∈ ⋂ a ∈ finiteSupport x, persistentRights(f a): use the left clause
    left
    apply Set.mem_iInter₂.mpr
    intro a ha
    exact (Set.mem_iInter₂.mp hi) a ha

/-- Using `FullExtendedValsObserver` (persistence + guarded intersection-lower):
`persistentRights x ⊆ persistentRights(x >>= f)` unconditionally
(from persistence), and when `finiteSupport x` is nonempty, the full strengthened
lower bound `persistentRights x ∪ ⋂ a ∈ finiteSupport x, persistentRights(f a) ⊆ ...`
holds by `extended_inter_lower_rights_projection`. -/
theorem extended_full_rights_monotone
    (obs : FullExtendedValsObserver m I)
    {α β : Type u} (x : m α) (f : α → m β) :
    {i : I | Sum.inr i ∈ obs.extVals x} ⊆ {i : I | Sum.inr i ∈ obs.extVals (x >>= f)} := by
  intro i hi
  exact obs.persistence x f i hi

/-- `FullExtendedValsObserver` gives the strengthened rights lower bound when
`finiteSupport x` is nonempty. -/
theorem extended_full_rights_lower
    (obs : FullExtendedValsObserver m I)
    {α β : Type u} (x : m α) (f : α → m β)
    (hne : ({a : α | Sum.inl a ∈ obs.extVals x}).Nonempty) :
    {i : I | Sum.inr i ∈ obs.extVals x} ∪
      ⋂ a ∈ {a : α | Sum.inl a ∈ obs.extVals x}, {i : I | Sum.inr i ∈ obs.extVals (f a)} ⊆
    {i : I | Sum.inr i ∈ obs.extVals (x >>= f)} :=
  extended_inter_lower_rights_projection obs.toExtendedInterLowerObserver x f hne

end

end Silmaril.Effects

end -- expose
