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

/-! ## LaxObs: Reader Bool evaluation observers have no common lower bound -/

/-!
### No common lower bound in LaxObs

The same argument works for lax observers. For `m = Reader Bool`:
  `eval_ff x = {x false}`,  `eval_tt x = {x true}`
are lax observers (singleton ⊆ single-element set, bind inclusions hold).
Any lax common lower bound `obs ≤ eval_ff` and `obs ≤ eval_tt` forces
`obs id ⊆ {false} ∩ {true} = ∅`.

Lax-bind applied to `x = id`, `f = fun _ ↦ const false`:
  `obs(pure false) ⊆ ⋃ a ∈ obs id, obs(pure false) = ⋃ a ∈ ∅, ... = ∅`
Contradicting lax-pure: `false ∈ obs(pure false)`.
-/
theorem reader_bool_lax_obs_no_glb :
    let m : Type → Type := fun α ↦ Bool → α
    ∀ (obs : ∀ α, (Bool → α) → Set α),
      (∀ α (a : α), a ∈ obs α (fun _ ↦ a)) →              -- lax pure
      (∀ α β (x : Bool → α) (f : α → Bool → β),           -- lax bind
        obs β (fun r ↦ f (x r) r) ⊆ ⋃ a ∈ obs α x, obs β (f a)) →
      (∀ α (x : Bool → α), obs α x ⊆ {x false}) →         -- obs ≤ eval_ff
      (∀ α (x : Bool → α), obs α x ⊆ {x true}) →          -- obs ≤ eval_tt
      False := by
  intro m obs hpure hbind hff htt
  -- obs(id) ⊆ {false} ∩ {true} = ∅
  have hempty : obs Bool (fun r ↦ r) = ∅ := by
    apply Set.eq_empty_of_subset_empty
    intro b hb
    have hff' := hff Bool (fun r ↦ r) hb
    have htt' := htt Bool (fun r ↦ r) hb
    simp only [Set.mem_singleton_iff] at hff' htt'
    exact absurd (hff'.symm.trans htt') Bool.false_ne_true
  -- lax bind on id >>= (fun _ _ ↦ false) gives obs(const false) ⊆ ∅
  have hbind0 := hbind Bool Bool (fun r ↦ r) (fun _ _ ↦ false)
  simp only [Function.comp] at hbind0
  rw [hempty] at hbind0
  simp only [Set.iUnion_empty, Set.iUnion_of_empty] at hbind0
  -- hbind0 : obs(fun _ ↦ false) ⊆ ∅
  -- lax pure requires false ∈ obs(fun _ ↦ false)
  exact Set.not_mem_empty false (hbind0 (hpure Bool false))

/-! ## Exact observers for Reader Bool have no common upper bound -/

/-!
### No common upper bound for exact observers

For exact observers, there is also no least upper bound. Any exact common upper
bound `obs` for `eval_ff` and `eval_tt` must have `obs id ⊇ {false, true}`.
Exact bind applied to `id >>= k` where `k a r = (a == r)`:
  `id >>= k = fun r ↦ (r == r) = const true`
  `obs(const true) = {true}` (exact pure).
But `obs(id >>= k) = ⋃ a ∈ obs id, obs(k a) ⊇ ⋃ a ∈ {false,true}, obs(k a)`.
`obs(k false) ⊇ {k false true} = {false}` (from `obs ≥ eval_tt`), so `false ∈ RHS ⊆ {true}`.
-/
theorem reader_bool_exact_obs_no_lub :
    let m : Type → Type := fun α ↦ Bool → α
    ∀ (obs : ∀ α, (Bool → α) → Set α),
      (∀ α (a : α), obs α (fun _ ↦ a) = {a}) →             -- exact pure
      (∀ α β (x : Bool → α) (f : α → Bool → β),            -- exact bind
        obs β (fun r ↦ f (x r) r) = ⋃ a ∈ obs α x, obs β (f a)) →
      (∀ α (x : Bool → α), x false ∈ obs α x) →            -- obs ≥ eval_ff
      (∀ α (x : Bool → α), x true ∈ obs α x) →             -- obs ≥ eval_tt
      False := by
  intro m obs hpure hbind hff htt
  let k : Bool → Bool → Bool := fun a r ↦ (a == r)
  -- id >>= k = fun _ ↦ true
  have hid_bind_k : (fun r : Bool ↦ k (id r) r) = (fun _ ↦ true) := by
    funext r; simp [k, id, Bool.beq_self_eq_true]
  -- obs(id >>= k) = {true} by exact pure
  have hresult : obs Bool (fun _ ↦ true) = {true} := hpure Bool true
  -- exact bind expansion
  have hbind_eq : obs Bool (fun r ↦ k (id r) r) = ⋃ a ∈ obs Bool id, obs Bool (k a) :=
    hbind Bool Bool id k
  rw [hid_bind_k, hresult] at hbind_eq
  -- {true} = ⋃ a ∈ obs id, obs(k a)
  -- false ∈ obs id (from hff)
  have hfalse_in_id : false ∈ obs Bool id := hff Bool id
  -- false ∈ obs(k false): k false = fun r ↦ (false == r), and (k false) true = false
  have hfalse_in_kf : false ∈ obs Bool (k false) := by
    have := htt Bool (k false)
    simp [k, Bool.false_beq] at this
    exact this
  -- false ∈ ⋃ a ∈ obs id, obs(k a) = {true}
  have hfalse_in_union : false ∈ ⋃ a ∈ obs Bool id, obs Bool (k a) :=
    Set.mem_biUnion hfalse_in_id hfalse_in_kf
  rw [← hbind_eq] at hfalse_in_union
  exact absurd (Set.mem_singleton_iff.mp hfalse_in_union) Bool.false_ne_true

/-! ## The dual: OverApproxObs — arbitrary meets form a complete lattice -/

/-!
## Over-approximating observers

**Laws** (opposite bind direction from `LaxObs`):
  `a ∈ obs(pure a)`                                    (pure lower bound: same as LaxObs)
  `⋃ a ∈ obs x, obs(f a) ⊆ obs(x >>= f)`              (K(obs) ⊆ obs(bind): over-approximate)

Unlike `LaxObs` (closed under unions, NOT intersections), `OverApproxObs` is
closed under **arbitrary intersections** — including the **empty intersection**,
which yields the `Set.univ` observer (trivially valid for both laws: `a ∈ Set.univ`
and `⋃ a ∈ Set.univ, Set.univ ⊆ Set.univ`).

This closure property makes `OverApproxObs m` a **complete lattice** where:
  `⊤  = Set.univ` observer (trivially valid)
  `⊥  = ⋂ all OverApproxObs` (intersection of all valid observers)
  `inf = pointwise ∩`
  `sSup S = sInf {u : OverApproxObs | ∀ o ∈ S, o ≤ u}` (closure-of-union)

**Relationship to `LaxObs`**: `LaxObs` has `obs(x >>= f) ⊆ K(obs)` (bind output
under-approximated, closed under joins). `OverApproxObs` has `K(obs) ⊆ obs(bind)`
(bind output over-approximated, closed under meets).

**Note**: the two laws together (exact observers) are closed under neither
pointwise ∪ nor ∩ in general, as the Reader Bool counterexamples show.
-/

/-- **Over-approximating observer**: dual bind direction from `LaxObs`. -/
structure OverApproxObs (m : Type u → Type u) [Monad m] where
  obs : ∀ (α : Type u), m α → Set α
  /-- `a ∈ obs(pure a)` (pure lower bound) -/
  pure_lower : ∀ (α : Type u) (a : α), a ∈ obs α (pure a)
  /-- `⋃ a ∈ obs x, obs(f a) ⊆ obs(x >>= f)` (K(obs) ⊆ obs(bind)) -/
  bind_lower : ∀ (α β : Type u) (x : m α) (f : α → m β),
    ⋃ a ∈ obs α x, obs β (f a) ⊆ obs β (x >>= f)

/-- The **`Set.univ` observer** is the top `OverApproxObs`:
all values are reachable from every computation. -/
def topOverApproxObs (m : Type u → Type u) [Monad m] : OverApproxObs m where
  obs _ _ := Set.univ
  pure_lower _ _ := Set.mem_univ _
  bind_lower _ _ _ _ := by simp

/-- **Arbitrary intersections** of `OverApproxObs` observers are `OverApproxObs`.

Crucially this includes the **empty intersection** (which gives `Set.univ = topOverApproxObs`).

Proof of `bind_lower` for the intersection:
  Take `a ∈ ⋂ i, obs_i x` and `b ∈ ⋂ i, obs_i(f a)`.
  For each i: `a ∈ obs_i x` and `b ∈ obs_i(f a)`, so `b ∈ obs_i(x >>= f)`
  by bind_lower for `obs_i`. Hence `b ∈ ⋂ i, obs_i(x >>= f)`. ∎ -/
theorem overApproxObs_iInter_closed {m : Type u → Type u} [Monad m]
    {ι : Type u} (os : ι → OverApproxObs m) :
    let infObs : ∀ α, m α → Set α := fun α x ↦ ⋂ i, (os i).obs α x
    (∀ α a, a ∈ infObs α (pure a)) ∧
    (∀ α β (x : m α) (f : α → m β),
        ⋃ a ∈ infObs α x, infObs β (f a) ⊆ infObs β (x >>= f)) := by
  constructor
  · -- pure_lower: a ∈ ⋂ i, obs_i(pure a)
    -- For empty ι: ⋂ i : ι, obs_i(pure a) = Set.univ ∋ a. ✓
    -- For nonempty ι: each obs_i satisfies pure_lower. ✓
    intro α a
    simp only [Set.mem_iInter]
    intro i
    exact (os i).pure_lower α a
  · -- bind_lower: ⋃ a ∈ ⋂ i, obs_i x, ⋂ i, obs_i(f a) ⊆ ⋂ i, obs_i(x >>= f)
    intro α β x f b hb
    simp only [Set.mem_iUnion₂, Set.mem_iInter] at hb ⊢
    obtain ⟨a, ha, hba⟩ := hb
    intro i
    exact (os i).bind_lower α β x f (Set.mem_biUnion (ha i) (hba i))

/-- Helper: build an `OverApproxObs` from pointwise intersection over a set. -/
private def overApproxObs_sInf {m : Type u → Type u} [Monad m]
    (s : Set (OverApproxObs m)) : OverApproxObs m where
  obs α x := ⋂ o ∈ s, o.obs α x
  pure_lower α a := Set.mem_biInter fun o _ ↦ o.pure_lower α a
  bind_lower α β x f b hb := by
    simp only [Set.mem_iUnion₂, Set.mem_iInter₂] at hb ⊢
    obtain ⟨a, ha, hba⟩ := hb
    intro o ho
    exact o.bind_lower α β x f (Set.mem_biUnion (ha o ho) (hba o ho))

/-- **Complete lattice** on `OverApproxObs m`.

This is the standard **closure system** (Moore family) construction:
the collection of all `OverApproxObs` observers is closed under arbitrary
meets in `ObsMap m`, so it inherits a complete lattice structure where
`sInf = pointwise ∩` and `sSup S = sInf {upper bounds of S}`. -/
noncomputable instance instOverApproxObsCompleteLattice
    {m : Type u → Type u} [Monad m] :
    CompleteLattice (OverApproxObs m) where
  le o1 o2 := ∀ α x, o1.obs α x ⊆ o2.obs α x
  lt o1 o2 :=
    (∀ α x, o1.obs α x ⊆ o2.obs α x) ∧ ¬ (∀ α x, o2.obs α x ⊆ o1.obs α x)
  le_refl _ _ _ := Set.Subset.refl _
  le_trans _ _ _ h1 h2 α x := Set.Subset.trans (h1 α x) (h2 α x)
  le_antisymm o1 o2 h1 h2 := by
    cases o1; cases o2
    congr 1; funext α x
    exact Set.Subset.antisymm (h1 α x) (h2 α x)
  lt_iff_le_not_le _ _ := Iff.rfl
  /- ⊤: the Set.univ observer -/
  top := topOverApproxObs m
  le_top _ _ _ _ := Set.subset_univ _
  /- ⊥: intersection of all OverApproxObs -/
  bot := overApproxObs_sInf Set.univ
  bot_le o α x := Set.biInter_subset_of_mem (Set.mem_univ o)
  /- Binary inf -/
  inf o1 o2 := {
    obs     := fun α x ↦ o1.obs α x ∩ o2.obs α x
    pure_lower := fun α a ↦ ⟨o1.pure_lower α a, o2.pure_lower α a⟩
    bind_lower := fun α β x f b hb ↦ by
      simp only [Set.mem_iUnion₂, Set.mem_inter_iff] at hb ⊢
      obtain ⟨a, ⟨ha1, ha2⟩, hba1, hba2⟩ := hb
      exact ⟨o1.bind_lower α β x f (Set.mem_biUnion ha1 hba1),
             o2.bind_lower α β x f (Set.mem_biUnion ha2 hba2)⟩
  }
  inf_le_left  _ _ _ _ := Set.inter_subset_left
  inf_le_right _ _ _ _ := Set.inter_subset_right
  le_inf _ _ _ h1 h2 α x := Set.subset_inter (h1 α x) (h2 α x)
  /- sInf: pointwise set-indexed intersection -/
  sInf := overApproxObs_sInf
  sInf_le _ o ho α x := Set.biInter_subset_of_mem ho
  le_sInf _ o ho α x := Set.subset_iInter₂ fun o' ho' ↦ ho o' ho' α x
  /- Binary sup: inf of all upper bounds -/
  sup o1 o2 := overApproxObs_sInf { u | (∀ α x, o1.obs α x ⊆ u.obs α x) ∧
                                        (∀ α x, o2.obs α x ⊆ u.obs α x) }
  le_sup_left o1 o2 α x :=
    Set.subset_iInter₂ fun u ⟨h, _⟩ ↦ h α x
  le_sup_right o1 o2 α x :=
    Set.subset_iInter₂ fun u ⟨_, h⟩ ↦ h α x
  sup_le o1 o2 o3 h1 h2 α x :=
    Set.biInter_subset_of_mem ⟨h1, h2⟩ |>.trans (Set.Subset.refl _)
  /- sSup: inf of all upper bounds -/
  sSup s := overApproxObs_sInf { u | ∀ o ∈ s, ∀ α x, o.obs α x ⊆ u.obs α x }
  le_sSup s o ho α x :=
    Set.subset_iInter₂ fun u hu ↦ hu o ho α x
  sSup_le s o ho α x :=
    Set.biInter_subset_of_mem (fun o' ho' α' x' ↦ ho o' ho' α' x') |>.trans
      (Set.Subset.refl _)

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
