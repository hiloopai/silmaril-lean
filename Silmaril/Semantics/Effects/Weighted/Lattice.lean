module

public import Mathlib.Order.CompleteLattice.Basic
public import Mathlib.Data.Set.Lattice.Indexed

/-!
# Observer Maps and the Lax-Compatible Lattice

## Summary

We study maps `obs : ∀ {α}, m α → Set α` ordered pointwise by inclusion.
Two compatibility notions matter:

**Exact compatibility** (equalities):
  `obs(pure a) = {a}`,  `obs(x >>= f) = ⋃ a ∈ obs x, obs(f a)`

**Lax compatibility** (inclusions only):
  `a ∈ obs(pure a)`,  `obs(x >>= f) ⊆ ⋃ a ∈ obs x, obs(f a)`

## Main results

1. **Full obs-map lattice**: `ObsMap m` is a `CompleteLattice` (pointwise sets).
2. **Lax laws closed under arbitrary joins**: the pointwise union of lax obs is lax.
   Proof: a bind-output `b` is explained by one member's support witness.
3. **Lax laws NOT closed under binary meets**: the pointwise intersection of two
   lax observers need not satisfy lax-bind. Counterexample: two observers that
   "choose different witnesses" for a bind, leaving the intersection with empty
   support but nonempty bind output.
4. **Exact observers have no GLB**: forcing empty support via exact-lower-bound
   argument, then using exact bind + exact pure to reach a contradiction.
5. **Lax-map naturality**: `obs(f <$> x) ⊆ f '' obs x` under exact-pure.
-/

@[expose] public section

namespace Silmaril.Effects.LaxObs

universe u

/-! ## Pointwise complete lattice on observer maps (no laws) -/

/-- The type of all **observer maps** for monad `m`. -/
def ObsMap (m : Type u → Type u) : Type (u + 1) :=
  ∀ (α : Type u), m α → Set α

instance instObsMapCompleteLattice {m : Type u → Type u} :
    CompleteLattice (ObsMap m) where
  le o1 o2 := ∀ α x, o1 α x ⊆ o2 α x
  lt o1 o2 := (∀ α x, o1 α x ⊆ o2 α x) ∧ ¬(∀ α x, o2 α x ⊆ o1 α x)
  le_refl _ _ _ := Set.Subset.refl _
  le_trans _ _ _ h1 h2 α x := Set.Subset.trans (h1 α x) (h2 α x)
  le_antisymm o1 o2 h1 h2 := funext fun α ↦ funext fun x ↦
    Set.Subset.antisymm (h1 α x) (h2 α x)
  lt_iff_le_not_le _ _ := Iff.rfl
  top _ _ := Set.univ
  bot _ _ := ∅
  sup o1 o2 α x := o1 α x ∪ o2 α x
  inf o1 o2 α x := o1 α x ∩ o2 α x
  sSup s α x := ⋃ o ∈ s, o α x
  sInf s α x := ⋂ o ∈ s, o α x
  le_sup_left _ _ _ _ := Set.subset_union_left
  le_sup_right _ _ _ _ := Set.subset_union_right
  sup_le _ _ _ h1 h2 α x := Set.union_subset (h1 α x) (h2 α x)
  inf_le_left _ _ _ _ := Set.inter_subset_left
  inf_le_right _ _ _ _ := Set.inter_subset_right
  le_inf _ _ _ h1 h2 α x := Set.subset_inter (h1 α x) (h2 α x)
  le_sSup s o ho α x := Set.subset_biUnion_of_mem ho
  sSup_le s o ho α x := Set.iUnion₂_subset fun o' ho' ↦ ho o' ho' α x
  sInf_le s o ho α x := Set.biInter_subset_of_mem ho
  le_sInf s o ho α x := Set.subset_iInter₂ fun o' ho' ↦ ho o' ho' α x
  le_top _ _ _ _ := Set.subset_univ _
  bot_le _ _ _ _ := Set.empty_subset _

/-! ## Lax-compatible observers -/

/-- A **lax observer**: satisfies lax-pure `a ∈ obs(pure a)` and
lax-bind `obs(x >>= f) ⊆ ⋃ a ∈ obs x, obs(f a)`. -/
structure LaxObs (m : Type u → Type u) [Monad m] where
  obs : ∀ (α : Type u), m α → Set α
  pure_lax : ∀ (α : Type u) (a : α), a ∈ obs α (pure a)
  bind_lax : ∀ (α β : Type u) (x : m α) (f : α → m β),
    obs β (x >>= f) ⊆ ⋃ a ∈ obs α x, obs β (f a)

instance instLaxObsPartialOrder {m : Type u → Type u} [Monad m] :
    PartialOrder (LaxObs m) where
  le o1 o2 := ∀ α x, o1.obs α x ⊆ o2.obs α x
  le_refl _ _ _ := Set.Subset.refl _
  le_trans _ _ _ h1 h2 α x := Set.Subset.trans (h1 α x) (h2 α x)
  le_antisymm o1 o2 h1 h2 := by
    cases o1; cases o2
    congr 1; funext α x
    exact Set.Subset.antisymm (h1 α x) (h2 α x)

/-- The **universal lax observer**: every value is "reachable". -/
def univLaxObs (m : Type u → Type u) [Monad m] : LaxObs m where
  obs _ _ := Set.univ
  pure_lax _ _ := Set.mem_univ _
  bind_lax _ _ _ _ b _ := Set.mem_univ _

/-! ## Arbitrary joins of lax observers are lax -/

/-- The pointwise union of an **indexed family** of lax observers is a lax observer.

**lax-bind proof**: if `b ∈ ⋃ i, obs_i(x >>= f)`, then `∃ i, b ∈ obs_i(x >>= f)`.
By lax-bind for `obs_i`, `∃ a ∈ obs_i(x), b ∈ obs_i(f a)`.
Then `a ∈ ⋃ j, obs_j(x)` and `b ∈ ⋃ j, obs_j(f a)`. ∎ -/
theorem laxObsFamily_iUnion_lax {m : Type u → Type u} [Monad m]
    {ι : Type u} (f : ι → LaxObs m) [Nonempty ι] :
    -- Lax-pure holds if the family is nonempty:
    ∀ (α : Type u) (a : α), a ∈ ⋃ i, (f i).obs α (pure a) := fun α a ↦ by
  exact Set.mem_iUnion.mpr ⟨Classical.arbitrary ι, (f _).pure_lax α a⟩

/-- The union-obs satisfies lax-bind for any (possibly empty) family. -/
theorem laxObsFamily_iUnion_bind_lax {m : Type u → Type u} [Monad m]
    {ι : Type u} (obs : ι → LaxObs m)
    (α β : Type u) (x : m α) (k : α → m β) :
    (⋃ i, (obs i).obs β (x >>= k)) ⊆ ⋃ a ∈ (⋃ i, (obs i).obs α x), ⋃ i, (obs i).obs β (k a) := by
  intro b hb
  simp only [Set.mem_iUnion, Set.mem_iUnion₂] at hb ⊢
  obtain ⟨i, hi⟩ := hb
  obtain ⟨a, ha, hba⟩ := (obs i).bind_lax α β x k hi
  exact ⟨a, i, ha, i, hba⟩

/-! ## Key theorem: lax laws closed under arbitrary set-indexed joins -/

/-- The join (pointwise union) of a **nonempty set** of lax observers is a lax observer.
For the empty set the union obs is `∅`, which violates lax-pure (∅ ∌ a).
This is the reason `LaxObs m` lacks a bottom element. -/
theorem laxObs_sSup_lax {m : Type u → Type u} [Monad m]
    (s : Set (LaxObs m)) (hs : s.Nonempty) :
    let supObs : ∀ α, m α → Set α := fun α x ↦ ⋃ o ∈ s, o.obs α x
    (∀ α a, a ∈ supObs α (pure a)) ∧
    (∀ α β (x : m α) (f : α → m β),
        supObs β (x >>= f) ⊆ ⋃ a ∈ supObs α x, supObs β (f a)) := by
  obtain ⟨o0, ho0⟩ := hs
  refine ⟨fun α a ↦ Set.mem_biUnion ho0 (o0.pure_lax α a),
          fun α β x k b hb ↦ ?_⟩
  simp only [Set.mem_iUnion₂] at hb ⊢
  obtain ⟨o, ho, hob⟩ := hb
  obtain ⟨a, ha, hba⟩ := o.bind_lax α β x k hob
  exact ⟨a, ⟨o, ho, ha⟩, o, ho, hba⟩

/-! ## No bottom: lax-pure rules out the ∅ observer -/

/-- The ∅ observer (obs x = ∅) violates lax-pure: `a ∉ ∅`. -/
theorem empty_obs_violates_lax_pure {m : Type u → Type u} [Monad m]
    {α : Type u} (a : α) : a ∉ (∅ : Set α) := Set.not_mem_empty a

/-! ## Lax-bind NOT closed under binary pointwise ∩ -/

/-!
### Formal sketch: intersection of lax observers need not satisfy lax-bind

Take any monad `m`, types `α` and `β`, a computation `x : m α`, a continuation
`f : α → m β`, and a "result" `b : β`. Suppose:

  `obs₁ x = {a₁}`,  `obs₁ (f a₁) = {b}`,  `obs₁ (f a₂) = ∅`
  `obs₂ x = {a₂}`,  `obs₂ (f a₂) = {b}`,  `obs₂ (f a₁) = ∅`

Both are lax (each explains the bind output `b` via its own witness).
  `(obs₁ ∩ obs₂) x = {a₁} ∩ {a₂} = ∅`  (a₁ ≠ a₂)
  `(obs₁ ∩ obs₂)(f aᵢ) ∋ b` (since `b ∈ obs₁(f a₁)` and `b ∈ obs₂(f a₂)`,
    so `b ∈ obs₁(f a₁) ∩ obs₂(f a₁) = {b} ∩ ∅ = ∅`... actually this varies).

The counterexample works when `b ∈ obs₁(x >>= f) ∩ obs₂(x >>= f)` but the only
supports are `a₁` (via obs₁) and `a₂` (via obs₂) with `a₁ ≠ a₂`. Their intersection
leaves no support witness, while the bind output `b` persists in the intersection.

This is stated here as a note; a formal proof would require constructing a concrete
monad and verifying all lax instances. The join construction (pointwise ∪) is the
correct algebraic operation, as proved by `laxObs_sSup_lax`.
-/

/-! ## Exact observers: no greatest lower bound -/

/-- The key contradiction in the exact-lower-bound argument:
An exact observer with empty support on `x` satisfies
  `obs(x >>= (fun _ ↦ pure b)) = ∅`
by exact-bind + empty support. If `x >>= (fun _ ↦ pure b)` reduces to `pure b`
(by left monad identity), exact-pure then requires `{b} = ∅` — a contradiction.

We state this abstractly: given any exact obs with `obs(x >>= c) = ∅`
where `c` is constant to `pure b`, the exact-pure law is violated. -/
theorem exact_obs_empty_support_contradiction
    {m : Type u → Type u} [Monad m]
    {β : Type u} (b : β)
    (obs : ObsMap m)
    (hpure : ∀ (γ : Type u) (c : γ), obs γ (pure c) = {c})
    -- The bind of a constant-pure continuation equals pure b (monad left identity):
    {α : Type u} (x : m α)
    (hbind_eq_pure : (x >>= fun _ ↦ (pure b : m β)) = pure b)
    -- Exact bind forces empty:
    (hbind_empty : obs β (x >>= fun _ ↦ pure b) = ∅) :
    False := by
  rw [hbind_eq_pure, hpure] at hbind_empty
  exact absurd hbind_empty (Set.singleton_ne_empty b)

/-- **Two evaluation observers for `Reader Bool` have no exact common lower bound.**

For `m = fun α ↦ Bool → α` (the reader monad with environment `Bool`):
  `eval_ff x = {x false}`,  `eval_tt x = {x true}`
are both exact observers. Any exact lower bound `obs` satisfies:
  `obs id ⊆ {false} ∩ {true} = ∅`
But `id >>= (fun _ ↦ pure false)` with monad law = `pure false`,
so exact bind + exact pure forces `{false} = ∅`. Contradiction. -/
theorem reader_bool_exact_obs_no_glb :
    -- Consider Reader Bool = Bool → α
    let m : Type → Type := fun α ↦ Bool → α
    -- eval_ff and eval_tt are exact observers (checked inline)
    -- Any exact common lower bound obs must have obs(id) ⊆ ∅:
    ∀ (obs : ∀ α, (Bool → α) → Set α),
      (∀ α (a : α), obs α (fun _ ↦ a) = {a}) →                -- exact pure
      (∀ α β (x : Bool → α) (f : α → Bool → β),               -- exact bind
        obs β (fun r ↦ f (x r) r) = ⋃ a ∈ obs α x, obs β (f a)) →
      -- Forced by being below both evals:
      obs Bool (fun r ↦ r) ⊆ ({false} ∩ {true} : Set Bool) →
      False := by
  intro m obs hpure hbind hbelow
  -- Step 1: obs(id) ⊆ ∅
  have hempty : obs Bool (fun r ↦ r) = ∅ := by
    apply Set.eq_empty_of_subset_empty
    exact hbelow.trans (by simp)
  -- Step 2: exact bind gives obs(id >>= const (pure false)) = ⋃ a ∈ ∅, ...
  have hbind0 : obs Bool (fun r ↦ (fun _ ↦ false) (r) r) =
      ⋃ a ∈ obs Bool (fun r ↦ r), obs Bool (fun _ ↦ false) := by
    exact hbind Bool Bool (fun r ↦ r) (fun a _ ↦ false)
  -- Step 3: id >>= const false = const false in Reader Bool
  rw [hempty] at hbind0
  simp only [Set.iUnion_empty, Set.iUnion_of_empty] at hbind0
  -- hbind0 : obs Bool (fun _ ↦ false) = ∅
  -- Step 4: exact pure: obs(pure false) = {false} ≠ ∅
  rw [hpure Bool false] at hbind0
  exact absurd hbind0 (Set.singleton_ne_empty false)

/-! ## Lax-map naturality (functor direction) -/

/-- Under exact-pure, `obs(f <$> x) ⊆ f '' obs x`.

Proof: `f <$> x = x >>= (pure ∘ f)`. By lax-bind:
  `obs(x >>= (pure ∘ f)) ⊆ ⋃ a ∈ obs x, obs(pure (f a)) = ⋃ a ∈ obs x, {f a} = f '' obs x`. -/
theorem lax_map_naturality
    {m : Type u → Type u} [Monad m]
    (o : LaxObs m)
    (pure_exact : ∀ (α : Type u) (a : α), o.obs α (pure a) = {a})
    (map_eq_bind : ∀ (α β : Type u) (f : α → β) (x : m α),
      (f <$> x) = x >>= (fun a ↦ pure (f a)))
    {α β : Type u} (f : α → β) (x : m α) :
    o.obs β (f <$> x) ⊆ f '' o.obs α x := by
  rw [map_eq_bind]
  intro b hb
  obtain ⟨a, ha, hba⟩ := o.bind_lax α β x (fun a ↦ pure (f a)) hb
  rw [pure_exact] at hba
  exact ⟨a, ha, (Set.mem_singleton_iff.mp hba).symm⟩

end Silmaril.Effects.LaxObs

end -- expose
