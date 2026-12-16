module

public import Silmaril.Proofs.SSA.RARelease.Sequence.Clock

/-! Realize a given numeric packing by a *different* rational memory
with unit intervals ending at nonnegative integers. Vacancies now lift. -/

@[expose] public section

namespace SSA.RARelease.Sequence.Proofs

open RADKL RARelease.Proofs Nom

variable {n : ℕ} {V : Type} {μ : Mem n V} {c : Tick n} {a b : View n} {d m : Msg n V}

def slot : Tick n := fun _ t => t.num.toNat

@[simp] theorem slot_nat (i : Fin n) (t : ℕ) : slot i (t : ℚ) = t := by simp [slot]

def Integral (μ : Mem n V) : Prop :=
  ∀ m ∈ μ, ∃ t : ℕ, m.time = t ∧ m.start = (t : ℚ) - 1

def point (c : Tick n) (a : View n) : View n := fun i => c i (a i)

def cell (c : Tick n) (m : Msg n V) : Msg n V :=
  ⟨m.loc, m.val, (c m.loc m.time : ℚ) - 1, point c m.view⟩

noncomputable def grid (c : Tick n) (μ : Mem n V) : Mem n V :=
  letI := Classical.decEq (Msg n V)
  μ.image (cell c)

theorem mem_grid : d ∈ grid c μ ↔ ∃ m ∈ μ, cell c m = d := by classical exact Finset.mem_image
theorem to_grid (h : m ∈ μ) : cell c m ∈ grid c μ := mem_grid.mpr ⟨_, h, rfl⟩

theorem unit_cell : Integral (grid c μ) := by
  intro d hit
  obtain ⟨m, _, rfl⟩ := mem_grid.mp hit
  exact ⟨_, rfl, rfl⟩

theorem apart_nat {s t : ℕ} (ne : s ≠ t) : (s : ℚ) ≤ (t : ℚ) - 1 ∨ (t : ℚ) ≤ (s : ℚ) - 1 := by
  rcases lt_or_gt_of_ne ne with h | h
  · left; apply le_sub_iff_add_le.mpr
    exact_mod_cast (show s + 1 ≤ t by omega)
  · right; apply le_sub_iff_add_le.mpr
    exact_mod_cast (show t + 1 ≤ s by omega)

theorem grid_ranks (h : Integral μ) : Ranks slot μ := by
  intro m hm d hd _
  obtain ⟨t, eq, _⟩ := h m hm
  obtain ⟨s, eq', _⟩ := h d hd
  rw [eq, eq', slot_nat, slot_nat]
  norm_cast

theorem grid_view (a : View n) : encodeView slot (point c a) = encodeView c a := by
  apply RA.View.ext_ts
  funext j
  simp [encodeView, point]

private theorem down_grid (ok : ValidMem μ) (ord : Ranks c μ) (ha : Down μ a) :
    Down (grid c μ) (point c a) := by
  intro i
  obtain ⟨m, hit, key, time, low⟩ := ha i
  refine ⟨cell c m, to_grid hit, key, ?_, fun j => ?_⟩
  · change (c m.loc m.time : ℚ) = c i (a i)
    rw [key, time]
  · change (c j (m.view j) : ℚ) ≤ c j (a j)
    have le := (compare ord (ok.causal _ hit) ha j).mpr (low j)
    rw [at_key, at_key] at le
    exact_mod_cast le

private theorem edge_grid (ok : ValidMem μ) (ord : Ranks c μ) (hd : d ∈ μ) (hm : m ∈ μ)
    (e : Edge (grid c μ) (cell c d) (cell c m)) : Edge μ d m := by
  refine ⟨hd, hm, fun eq => e.2.2.1 (congrArg (cell c) eq), ?_⟩
  apply coord ord (ok.causal _ hd) (ok.causal _ hm)
  rw [at_key, at_key]
  have eq : (c m.loc (d.view m.loc) : ℚ) = c m.loc (m.view m.loc) := e.2.2.2
  exact_mod_cast eq

private theorem path_grid (ok : ValidMem μ) (ord : Ranks c μ) {s t}
    (p : Relation.TransGen (Edge (grid c μ)) s t) :
    s ∈ grid c μ ∧ ∀ d ∈ μ, ∀ m ∈ μ, cell c d = s → cell c m = t →
      Relation.TransGen (Edge μ) d m := by
  induction p with
  | single e =>
    refine ⟨e.1, ?_⟩
    rintro d hd m hm rfl rfl
    exact .single (edge_grid ok ord hd hm e)
  | tail _ e ih =>
    obtain ⟨f, hf, eq⟩ := mem_grid.mp e.1
    refine ⟨ih.1, ?_⟩
    rintro d hd m hm a rfl
    exact .tail (ih.2 _ hd _ hf a eq) (edge_grid ok ord hf hm (eq.symm ▸ e))

theorem grid_valid (ok : ValidMem μ) (ord : Ranks c μ) : ValidMem (grid c μ) := by
  obtain ⟨e, he⟩ := ok.inhabited
  refine ⟨⟨cell c e, to_grid he⟩, ?_, ?_, ?_, ?_⟩
  · intro d hit
    obtain ⟨_, eq, start⟩ := unit_cell _ hit
    rw [eq, start]; exact sub_lt_self _ zero_lt_one
  · intro a ha b hb eq ne
    obtain ⟨d, hd, rfl⟩ := mem_grid.mp ha
    obtain ⟨m, hm, rfl⟩ := mem_grid.mp hb
    exact apart_nat fun h => ne (congrArg (cell c) (occupied ok ord hd hm eq h))
  · intro d hit
    obtain ⟨m, hm, rfl⟩ := mem_grid.mp hit
    exact down_grid ok ord (ok.causal _ hm)
  · intro a cyc b hb key
    obtain ⟨ha, lift⟩ := path_grid ok ord cyc
    obtain ⟨d, hd, rfl⟩ := mem_grid.mp ha
    obtain ⟨m, hm, rfl⟩ := mem_grid.mp hb
    have le := (ord d hd m hm key.symm).mpr (ok.minimal _ (lift _ hd _ hd rfl rfl) _ hm key)
    change (c d.loc d.time : ℚ) ≤ c m.loc m.time
    exact_mod_cast le

theorem to_integral [Nominal ℕ V] {h : RA.WStore ℕ V} (rep : Represents c μ a h) :
    Represents slot (grid c μ) (point c a) h := by
  refine ⟨grid_valid rep.valid rep.ranks, down_grid rep.valid rep.ranks rep.down,
    grid_ranks unit_cell, by rw [grid_view]; exact rep.reader, fun i => ?_⟩
  obtain ⟨H, key, data⟩ := rep.cells i
  refine ⟨H, key, fun t v U => ?_⟩
  rw [data]
  constructor
  · rintro ⟨m, hm, rfl, eq, val, view⟩
    exact ⟨cell c m, to_grid hm, rfl, (slot_nat _ _).trans eq, val, (grid_view _).trans view⟩
  · rintro ⟨d, hd, loc, eq, val, view⟩
    obtain ⟨m, hm, rfl⟩ := mem_grid.mp hd
    change m.loc = i at loc
    subst i
    exact ⟨m, hm, rfl, (slot_nat _ _).symm.trans eq, val, (grid_view _).symm.trans view⟩

end SSA.RARelease.Sequence.Proofs
