module

public import Silmaril.Semantics.Relational.UB.WP.Pre.Defs
public import Silmaril.Semantics.Relational.UB.Bind.Thms

public section

namespace Silmaril.Proofs.Relational.UB.Catastrophic.Pre

open Silmaril.Relational.UB Silmaril.Relational.UB.Catastrophic

variable {α β γ : Type*}

/-! ### sSup helpers for Catastrophic α = WithTop (Set α) -/

/-- When `⊤ ∉ S`, the `sSup` of `S` in `Catastrophic α` is strictly below `⊤`.
`defined Set.univ` is an upper bound for all defined (non-top) elements, so
`sSup S ≤ defined Set.univ ≠ ⊤`. -/
theorem sSup_ne_top_of_not_top_mem {S : Set (Catastrophic α)} (hS : ⊤ ∉ S) :
    sSup S ≠ ⊤ := by
  have hle : sSup S ≤ Catastrophic.defined Set.univ := sSup_le fun x hx => by
    cases x using WithTop.recTopCoe with
    | top => exact absurd hx hS
    | coe s => exact WithTop.coe_le_coe.mpr (Set.subset_univ s)
  exact fun h => WithTop.coe_ne_top (a := Set.univ) (top_unique (h ▸ hle))

/-- When `⊤ ∉ S`, the forget-set of `sSup S` is the union of the forget-sets.
This is the sSup formula for `Catastrophic α = WithTop (Set α)`. -/
theorem sSup_forget_eq_biUnion {S : Set (Catastrophic α)} (hS : ⊤ ∉ S) :
    (sSup S).forget = ⋃ x ∈ S, x.forget := by
  apply le_antisymm
  · -- (sSup S).forget ⊆ ⋃ x ∈ S, x.forget
    have h : sSup S ≤ Catastrophic.defined (⋃ x ∈ S, x.forget) := sSup_le fun x hx => by
      cases x using WithTop.recTopCoe with
      | top => exact absurd hx hS
      | coe s =>
        apply WithTop.coe_le_coe.mpr
        intro a ha
        exact Set.mem_iUnion₂.mpr ⟨↑s, hx, ha⟩
    exact (Catastrophic.le_iff.mp h).1
  · -- ⋃ x ∈ S, x.forget ⊆ (sSup S).forget
    apply Set.iUnion₂_subset
    intro x hx
    exact forget_monotone (le_sSup hx)

/-! ### Join-preservation: bind · f preserves sSup -/

/-- `bind · f` preserves arbitrary suprema.
For `Catastrophic α = WithTop (Set α)`, bind union of result sets through `f` equals
the union of bound sets. The key algebraic fact is that the biUnion distributes over
biUnion, and `⊤`-tags propagate correctly. -/
theorem bind_first_sSup (S : Set (Catastrophic α)) (f : α → Catastrophic β) :
    bind (sSup S) f = sSup (S.image (bind · f)) := by
  apply le_antisymm
  · by_cases htop_img : ⊤ ∈ S.image (bind · f)
    · -- sSup image = ⊤ ≥ everything
      exact le_top.trans_eq (le_antisymm le_top (le_sSup htop_img)).symm
    · -- All bind x f ≠ ⊤ for x ∈ S
      have hall : ∀ x ∈ S, bind x f ≠ ⊤ := fun x hx h =>
        htop_img (h ▸ Set.mem_image_of_mem (bind · f) hx)
      -- Also ⊤ ∉ S since bind ⊤ f = ⊤
      have hS_ne_top : ⊤ ∉ S := fun h => hall ⊤ h (bind_top f)
      -- bind (sSup S) f ≠ ⊤
      have hbind_ne_top : bind (sSup S) f ≠ ⊤ := by
        rw [Ne, bind_eq_top_iff (sSup S) f]
        push Not
        refine ⟨sSup_ne_top_of_not_top_mem hS_ne_top, ?_⟩
        intro a ha
        rw [sSup_forget_eq_biUnion hS_ne_top] at ha
        obtain ⟨x, hx, hax⟩ := Set.mem_iUnion₂.1 ha
        -- bind x f ≠ ⊤, so from bind_eq_top_iff, f a ≠ ⊤ for a ∈ x.forget
        intro hfa
        exact hall x hx ((bind_eq_top_iff x f).mpr (Or.inr ⟨a, hax, hfa⟩))
      rw [Catastrophic.le_iff]
      constructor
      · -- (bind (sSup S) f).forget ⊆ (sSup (S.image (bind · f))).forget
        rw [forget_bind_of_ne_top hbind_ne_top,
            sSup_forget_eq_biUnion hS_ne_top,
            sSup_forget_eq_biUnion htop_img]
        intro c hc
        obtain ⟨a, ha, hca⟩ := Set.mem_iUnion₂.1 hc
        obtain ⟨x, hx, hax⟩ := Set.mem_iUnion₂.1 ha
        exact Set.mem_iUnion₂.2
          ⟨bind x f, Set.mem_image_of_mem _ hx,
           (forget_bind_of_ne_top (hall x hx)).symm ▸ Set.mem_iUnion₂.2 ⟨a, hax, hca⟩⟩
      · exact fun h => absurd h hbind_ne_top
  · -- sSup (image (bind · f) S) ≤ bind (sSup S) f (by monotonicity)
    apply sSup_le
    rintro y ⟨x, hx, rfl⟩
    exact bind_mono (le_sSup hx) (fun _ => le_rfl)

/-! ### GaloisConnection for leTarget -/

/-- The GaloisConnection `bind · f ⊣ (fun t => sSup {x | bind x f ≤ t})`. -/
theorem leTarget_gc (f : α → Catastrophic β) :
    GaloisConnection (fun x => bind x f)
      (fun t => sSup {x | bind x f ≤ t}) := by
  intro x t
  constructor
  · intro h; exact le_sSup h
  · intro hx
    calc bind x f
        ≤ bind (sSup {y | bind y f ≤ t}) f := bind_mono hx (fun _ => le_rfl)
      _ = sSup ({y | bind y f ≤ t}.image (bind · f)) := bind_first_sSup _ _
      _ ≤ t := sSup_le fun _ ⟨_, hy, he⟩ => he ▸ hy

/-! ### Meet-preservation for geTarget (stated as hypothesis) -/

/-- Under meet-preservation, the infimum of the satisfying set for `geTarget` satisfies it. -/
theorem geTarget_sInf_of_meetPreserving
    (f : α → Catastrophic β)
    (hf : ∀ (S : Set (Catastrophic α)), bind (sInf S) f = sInf (S.image (bind · f)))
    (t : Catastrophic β) : t ≤ bind (sInf {x | t ≤ bind x f}) f := by
  calc t
      ≤ sInf ({x | t ≤ bind x f}.image (bind · f)) :=
        le_sInf fun _ ⟨_, hx, he⟩ => he ▸ hx
    _ = bind (sInf {x | t ≤ bind x f}) f := (hf _).symm

/-! ### Non-attainment example for geTarget

Witness: the constant continuation `constZero = fun _ => defined {0}` on `Catastrophic ℕ`.
The satisfying set `{x | defined {0} ≤ bind x constZero}` equals `{x | x ≠ ⊥}`.
Its infimum is `⊥`: for each `n : ℕ`, `defined {n} ∈ S`, so `sInf S ≤ defined {n}`,
and `sInf S.forget ⊆ {n}` for all `n`; hence `sInf S.forget ⊆ ⋂ n, {n} = ∅`,
which forces `sInf S = ⊥`. But `bind ⊥ constZero = ⊥` and `defined {0} ⊄ ⊥`.
-/

private noncomputable def constZero : ℕ → Catastrophic ℕ := fun _ => defined {0}

/-- For the constant continuation `fun _ => defined {0}`:
the satisfying set for `geTarget _ (defined {0})` is precisely `{x | x ≠ ⊥}`. -/
private theorem constZero_sat_set :
    {x : Catastrophic ℕ | defined {0} ≤ bind x constZero} = {x | x ≠ ⊥} := by
  ext x
  simp only [Set.mem_ofPred_eq]
  cases x using WithTop.recTopCoe with
  | top => simp [bind_top, le_top]
  | coe s =>
    constructor
    · -- (defined {0} ≤ bind ↑s constZero) → ↑s ≠ ⊥
      intro h hbot
      -- hbot: ↑s = ⊥, so bind ↑s constZero = bind ⊥ constZero = ⊥
      rw [hbot, bind_bot] at h
      -- h : defined {0} ≤ ⊥
      exact absurd (le_bot_iff.mp h) ((defined_ne_bot_iff {0}).mpr (Set.singleton_nonempty 0))
    · -- ↑s ≠ ⊥ → (defined {0} ≤ bind ↑s constZero)
      intro hne
      have hs : s ≠ ∅ := fun he => hne (he ▸ rfl)
      show defined {0} ≤ bind (defined s) constZero
      rw [bind_defined_of_ne_top (fun a _ => show constZero a ≠ ⊤ from WithTop.coe_ne_top)]
      simp only [defined_le_defined, constZero, Catastrophic.forget_defined]
      -- Goal: {0} ⊆ ⋃ a ∈ s, {0}
      intro n hn
      simp only [Set.mem_singleton_iff] at hn
      subst hn
      exact Set.mem_iUnion₂.2 ⟨(Set.nonempty_iff_ne_empty.mpr hs).choose,
                                 (Set.nonempty_iff_ne_empty.mpr hs).choose_spec, rfl⟩

/-- The infimum of `{x : Catastrophic ℕ | x ≠ ⊥}` is `⊥`.
Proof: `sInf S ≤ defined {n}` for each `n : ℕ`, so `sInf S ≤ defined {0} ⊓ defined {1} = ⊥`. -/
private theorem sInf_ne_bot_eq_bot :
    sInf {x : Catastrophic ℕ | x ≠ ⊥} = ⊥ := by
  apply le_antisymm _ bot_le
  -- Each defined {n} is in the set, so sInf S ≤ defined {n} for all n.
  have h_le : ∀ n : ℕ, sInf {x : Catastrophic ℕ | x ≠ ⊥} ≤ defined {n} :=
    fun n => sInf_le ((defined_ne_bot_iff {n}).mpr (Set.singleton_nonempty n))
  -- sInf S ≤ defined {0} ⊓ defined {1} = ↑({0} ∩ {1}) = ↑∅ = ⊥
  calc sInf {x : Catastrophic ℕ | x ≠ ⊥}
      ≤ defined {0} ⊓ defined {1} := le_inf (h_le 0) (h_le 1)
    _ = ⊥ := by
        simp only [Catastrophic.defined, ← WithTop.coe_inf,
          (Set.disjoint_singleton.mpr (by omega : (0 : ℕ) ≠ 1)).eq_bot]
        rfl

theorem notBottom_pure_no_least :
    ¬ ∃ x : Catastrophic ℕ, notBottom Catastrophic.pure x ∧
      ∀ y, notBottom Catastrophic.pure y → x ≤ y := by
  simp only [notBottom, notUB, Pre, bind_pure]
  rintro ⟨x, hx, hleast⟩
  have h : x ≤ sInf {y : Catastrophic ℕ | y ≠ ⊥} := le_sInf hleast
  rw [sInf_ne_bot_eq_bot] at h
  exact hx (le_bot_iff.mp h)

/-- The non-attainment theorem: the candidate `geTargetCandidate f t` need not satisfy
`geTarget f t`. Monotonicity of `bind · f` alone does not give least preconditions. -/
theorem geTarget_candidate_not_satisfies :
    ∃ (f : ℕ → Catastrophic ℕ) (t : Catastrophic ℕ),
      ¬ geTarget f t (geTargetCandidate f t) := by
  refine ⟨constZero, defined {0}, ?_⟩
  simp only [geTarget, Pre, geTargetCandidate]
  rw [constZero_sat_set, sInf_ne_bot_eq_bot, bind_bot]
  -- Goal: ¬ (defined {0} ≤ ⊥)
  exact fun h => (defined_ne_bot_iff {0}).mpr (Set.singleton_nonempty 0) (le_bot_iff.mp h)

end Silmaril.Proofs.Relational.UB.Catastrophic.Pre
