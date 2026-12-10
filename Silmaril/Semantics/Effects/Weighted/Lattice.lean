module

public import Mathlib.Data.Set.Lattice.Bounded

/-!
# Pointwise order on observers

All observation maps form a complete lattice. Requiring pure membership and
an upper bound on bind preserves nonempty pointwise joins. Reader on `Bool`
shows why lower bounds can fail, even for two exact evaluation observers.
Reversing the bind inclusion gives a class closed under all intersections.
-/

@[expose] public section

namespace Silmaril.Effects

universe u v

/-- All observation maps, with the pointwise Pi lattice of sets. -/
abbrev ObsMap (m : Type u → Type u) := ∀ (α : Type u), m α → Set α

theorem ObsMap.sSup_apply {m : Type u → Type u} (s : Set (ObsMap m)) (α : Type u) (x : m α) :
    sSup s α x = ⋃ o ∈ s, o α x := by
  simp only [sSup_eq_iSup, iSup_apply, Set.iSup_eq_iUnion]

theorem ObsMap.sInf_apply {m : Type u → Type u} (s : Set (ObsMap m)) (α : Type u) (x : m α) :
    sInf s α x = ⋂ o ∈ s, o α x := by
  simp only [sInf_eq_iInf, iInf_apply, Set.iInf_eq_iInter]

/-- Every observed bind result has a witness among the observed inputs. -/
structure LaxObs (m : Type u → Type u) [Monad m] where
  obs : ObsMap m
  pure_lax : ∀ (α : Type u) (a : α), a ∈ obs α (pure a)
  bind_lax : ∀ (α β : Type u) (x : m α) (f : α → m β),
    obs β (x >>= f) ⊆ ⋃ a ∈ obs α x, obs β (f a)

variable {m : Type u → Type u} [Monad m]

instance : PartialOrder (LaxObs m) :=
  PartialOrder.lift LaxObs.obs (by rintro ⟨_, _, _⟩ ⟨_, _, _⟩ rfl; rfl)

/-- Universal support is lax if computations always have an inhabited result type.
Without this condition a bind out of an empty input type has no witness. -/
def univLaxObs (m : Type u → Type u) [Monad m]
    (h : ∀ (α : Type u), m α → Nonempty α) : LaxObs m where
  obs _ _ := Set.univ
  pure_lax _ _ := Set.mem_univ _
  bind_lax α _ x _ b _ := by
    obtain ⟨a⟩ := h α x
    exact Set.mem_iUnion₂.mpr ⟨a, Set.mem_univ a, Set.mem_univ b⟩

/-! ## Nonempty joins -/

theorem laxObsFamily_iUnion_lax {ι : Type v} (f : ι → LaxObs m) [Nonempty ι]
    (α : Type u) (a : α) : a ∈ ⋃ i, (f i).obs α (pure a) :=
  Set.mem_iUnion.mpr ⟨Classical.arbitrary ι, (f _).pure_lax α a⟩

/-- The bind inclusion alone also holds for an empty union. -/
theorem laxObsFamily_iUnion_bind_lax {ι : Type v} (o : ι → LaxObs m)
    (α β : Type u) (x : m α) (k : α → m β) :
    (⋃ i, (o i).obs β (x >>= k)) ⊆ ⋃ a ∈ (⋃ i, (o i).obs α x), ⋃ i, (o i).obs β (k a) := by
  intro b hb
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hb
  obtain ⟨a, ha, hba⟩ := Set.mem_iUnion₂.mp ((o i).bind_lax α β x k hi)
  exact Set.mem_iUnion₂.mpr ⟨a, Set.mem_iUnion.mpr ⟨i, ha⟩, Set.mem_iUnion.mpr ⟨i, hba⟩⟩

/-- The empty pointwise union fails pure membership. A nonempty union is lax. -/
theorem laxObs_sSup_lax (s : Set (LaxObs m)) (hs : s.Nonempty) :
    let supObs : ObsMap m := fun α x ↦ ⋃ o ∈ s, o.obs α x
    (∀ α a, a ∈ supObs α (pure a)) ∧
    (∀ α β (x : m α) (f : α → m β),
      supObs β (x >>= f) ⊆ ⋃ a ∈ supObs α x, supObs β (f a)) := by
  have := hs.to_subtype
  simpa only [Set.iUnion_subtype] using
    And.intro (laxObsFamily_iUnion_lax (fun i : s ↦ i.val))
      (laxObsFamily_iUnion_bind_lax (fun i : s ↦ i.val))

/-- The nonempty pointwise join as a bundled observer. -/
def LaxObs.join (s : Set (LaxObs m)) (hs : s.Nonempty) : LaxObs m :=
  ⟨fun α x ↦ ⋃ o ∈ s, o.obs α x, (laxObs_sSup_lax s hs).1, (laxObs_sSup_lax s hs).2⟩

theorem LaxObs.isLUB_join (s : Set (LaxObs m)) (hs : s.Nonempty) :
    IsLUB s (LaxObs.join s hs) :=
  ⟨fun o ho _ _ _ hb ↦ Set.mem_iUnion₂.mpr ⟨o, ho, hb⟩,
   fun _ h α x ↦ Set.iUnion₂_subset fun _ ho ↦ h ho α x⟩

theorem empty_obs_violates_lax_pure {α : Type u} (a : α) : a ∉ (∅ : Set α) :=
  fun h ↦ h.elim

/-- Exact pure and the bind formula for map give a bound by direct image. -/
theorem lax_map_naturality (o : LaxObs m)
    (pure_exact : ∀ (α : Type u) (a : α), o.obs α (pure a) = {a})
    (map_eq_bind : ∀ (α β : Type u) (f : α → β) (x : m α),
      (f <$> x) = x >>= (fun a ↦ pure (f a)))
    {α β : Type u} (f : α → β) (x : m α) :
    o.obs β (f <$> x) ⊆ f '' o.obs α x := by
  rw [map_eq_bind]
  intro b hb
  obtain ⟨a, ha, hba⟩ := Set.mem_iUnion₂.mp (o.bind_lax α β x (fun a ↦ pure (f a)) hb)
  exact ⟨a, ha, (Set.mem_singleton_iff.mp ((pure_exact β (f a)) ▸ hba)).symm⟩

/-! ## Reader obstructions -/

/-- The constant continuation must discard the first computation for this argument. -/
theorem exact_obs_empty_support_contradiction {β : Type u} (b : β) (obs : ObsMap m)
    (hpure : ∀ (γ : Type u) (c : γ), obs γ (pure c) = {c})
    {α : Type u} (x : m α)
    (hbind_eq_pure : (x >>= fun _ ↦ (pure b : m β)) = pure b)
    (hbind_empty : obs β (x >>= fun _ ↦ pure b) = ∅) : False := by
  rw [hbind_eq_pure, hpure] at hbind_empty
  exact Set.singleton_ne_empty b hbind_empty

/-- Evaluation at either environment preserves pure and bind exactly. -/
def readerEval (r : Bool) : ObsMap (ReaderM Bool) := fun _ x ↦ {x r}

theorem readerEval_pure (r : Bool) {α : Type} (a : α) :
    readerEval r α (pure a) = {a} := rfl

theorem readerEval_bind (r : Bool) {α β : Type} (x : ReaderM Bool α)
    (f : α → ReaderM Bool β) :
    readerEval r β (x >>= f) = ⋃ a ∈ readerEval r α x, readerEval r β (f a) := by
  rw [readerEval, readerEval, Set.biUnion_singleton]
  rfl

/-- A lower bound would observe no value for the environment query.
Binding that query to a constant still has to produce the constant. -/
theorem reader_bool_lax_obs_no_glb (obs : ObsMap (ReaderM Bool))
    (hpure : ∀ α (a : α), a ∈ obs α (fun _ ↦ a))
    (hbind : ∀ α β (x : Bool → α) (f : α → Bool → β),
      obs β (fun r ↦ f (x r) r) ⊆ ⋃ a ∈ obs α x, obs β (f a))
    (hff : obs ≤ readerEval false) (htt : obs ≤ readerEval true) : False := by
  obtain ⟨b, hb, _⟩ := Set.mem_iUnion₂.mp (hbind Bool Bool id (fun _ _ ↦ false) (hpure Bool false))
  exact Bool.false_ne_true ((hff Bool id hb).symm.trans (htt Bool id hb))

/-- The exact obstruction needs only the lower bound at the environment query. -/
theorem reader_bool_exact_obs_no_glb (obs : ObsMap (ReaderM Bool))
    (hpure : ∀ α (a : α), obs α (fun _ ↦ a) = {a})
    (hbind : ∀ α β (x : Bool → α) (f : α → Bool → β),
      obs β (fun r ↦ f (x r) r) = ⋃ a ∈ obs α x, obs β (f a))
    (hbelow : obs Bool id ⊆ ({false} ∩ {true} : Set Bool)) : False := by
  have h := hbind Bool Bool id (fun _ _ ↦ false)
  have he : obs Bool id = ∅ := Set.eq_empty_of_subset_empty (hbelow.trans (by simp))
  simp [he, hpure] at h

/-- Comparing the query with the environment always returns true. A common
upper bound would also observe the comparison of false with true. -/
theorem reader_bool_exact_obs_no_lub (obs : ObsMap (ReaderM Bool))
    (hpure : ∀ α (a : α), obs α (fun _ ↦ a) = {a})
    (hbind : ∀ α β (x : Bool → α) (f : α → Bool → β),
      obs β (fun r ↦ f (x r) r) = ⋃ a ∈ obs α x, obs β (f a))
    (hff : ∀ α (x : Bool → α), x false ∈ obs α x)
    (htt : ∀ α (x : Bool → α), x true ∈ obs α x) : False := by
  let k : Bool → Bool → Bool := fun a r ↦ a == r
  have h : false ∈ ⋃ a ∈ obs Bool id, obs Bool (k a) :=
    Set.mem_iUnion₂.mpr ⟨false, hff Bool id, htt Bool (k false)⟩
  rw [← hbind Bool Bool id k] at h
  simp [k, hpure] at h

/-! ## Arbitrary intersections -/

/-- The entire predicted bind union is included in the observed bind. -/
structure OverApproxObs (m : Type u → Type u) [Monad m] where
  obs : ObsMap m
  pure_lower : ∀ (α : Type u) (a : α), a ∈ obs α (pure a)
  bind_lower : ∀ (α β : Type u) (x : m α) (f : α → m β),
    ⋃ a ∈ obs α x, obs β (f a) ⊆ obs β (x >>= f)

instance : PartialOrder (OverApproxObs m) :=
  PartialOrder.lift OverApproxObs.obs (by rintro ⟨_, _, _⟩ ⟨_, _, _⟩ rfl; rfl)

/-- The empty intersection gives universal support, valid for every monad. -/
def topOverApproxObs (m : Type u → Type u) [Monad m] : OverApproxObs m where
  obs _ _ := Set.univ
  pure_lower _ _ := Set.mem_univ _
  bind_lower _ _ _ _ := Set.subset_univ _

theorem overApproxObs_iInter_closed {ι : Type v} (os : ι → OverApproxObs m) :
    let infObs : ObsMap m := fun α x ↦ ⋂ i, (os i).obs α x
    (∀ α a, a ∈ infObs α (pure a)) ∧
    (∀ α β (x : m α) (f : α → m β),
      ⋃ a ∈ infObs α x, infObs β (f a) ⊆ infObs β (x >>= f)) := by
  refine ⟨fun α a ↦ Set.mem_iInter.mpr fun i ↦ (os i).pure_lower α a, fun α β x f b hb ↦ ?_⟩
  simp only [Set.mem_iUnion₂, Set.mem_iInter] at hb ⊢
  obtain ⟨a, ha, hba⟩ := hb
  exact fun i ↦ (os i).bind_lower α β x f (Set.mem_iUnion₂.mpr ⟨a, ha i, hba i⟩)

instance : InfSet (OverApproxObs m) where
  sInf s :=
    ⟨fun α x ↦ ⋂ o : s, o.val.obs α x,
      (overApproxObs_iInter_closed (fun o : s ↦ o.val)).1,
      (overApproxObs_iInter_closed (fun o : s ↦ o.val)).2⟩

/-- Infima are pointwise intersections. Suprema are infima of the upper bounds. -/
noncomputable instance instOverApproxObsCompleteLattice : CompleteLattice (OverApproxObs m) :=
  completeLatticeOfInf (OverApproxObs m) fun s ↦
    ⟨fun o ho α x ↦ Set.iInter_subset (fun i : s ↦ i.val.obs α x) ⟨o, ho⟩,
     fun _ h α x ↦ Set.subset_iInter fun i : s ↦ h i.property α x⟩

theorem OverApproxObs.sInf_apply (s : Set (OverApproxObs m)) (α : Type u) (x : m α) :
    (sInf s).obs α x = ⋂ o ∈ s, o.obs α x :=
  Set.iInter_subtype _ _

theorem OverApproxObs.sSup_eq (s : Set (OverApproxObs m)) :
    sSup s = sInf (upperBounds s) := rfl

theorem OverApproxObs.top_eq : (⊤ : OverApproxObs m) = topOverApproxObs m :=
  le_antisymm (fun _ _ ↦ Set.subset_univ _) le_top

end Silmaril.Effects

end
