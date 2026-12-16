module

public import Silmaril.SSA.SSANesting.Defs
import Silmaril.Proofs.SSA.SSANesting.Graph

/-! Deleting unreachable blocks in Krishnaswami's (N2′). -/

public section

namespace SSA.Ord.Flow.Proofs

variable {B X Y B' : Type} {F : Flow B X Y} {ι : B' → B} {hι : Function.Injective ι}

private theorem lift_node (hr : ∀ b, F.Reach (some b) ↔ ∃ i, ι i = b)
    {n : Option B} (hn : F.Reach n) : ∃ n' : Option B', n'.map ι = n := by
  cases n with
  | none => exact ⟨none, rfl⟩
  | some b =>
    obtain ⟨i, rfl⟩ := (hr b).mp hn
    exact ⟨some i, rfl⟩

private theorem reach_image (hr : ∀ b, F.Reach (some b) ↔ ∃ i, ι i = b)
    (n : Option B') : F.Reach (n.map ι) := by
  cases n with
  | none => exact reach_main
  | some i => exact (hr _).mpr ⟨i, rfl⟩

/-- (N2′) Removing unreachable blocks preserves every live-in set of the survivors. -/
theorem live_comap (hr : ∀ b, F.Reach (some b) ↔ ∃ i, ι i = b) (n : Option B') :
    (F.comap ι hι).live n = F.live (n.map ι) := by
  ext x
  constructor
  · intro hx
    induction hx with
    | here hu hk => exact .here hu hk
    | back he _ hk ih => exact .back he ih hk
  · suffices ∀ m, F.Live x m → ∀ n : Option B', n.map ι = m → (F.comap ι hι).Live x n from
      fun hx => this _ hx n rfl
    intro m hx
    induction hx with
    | here hu hk =>
      rintro n rfl
      exact .here hu hk
    | @back m i he _ hk ih =>
      rintro n rfl
      obtain ⟨j, rfl⟩ := (hr i).mp ((reach_image hr n).edge he)
      exact .back (i := j) he (ih (some j) rfl) hk

/-- (N2′) Nesting is preserved in both directions, even through intermediate binders. -/
theorem nests_comap_iff (hr : ∀ b, F.Reach (some b) ↔ ∃ i, ι i = b)
    (h : F.live none ⊆ F.inp) (p n : Option B') :
    (F.comap ι hι).Nests p n ↔ F.Nests (p.map ι) (n.map ι) := by
  have direct : ∀ a m : Option B',
      (F.comap ι hι).DirectNest a m ↔ F.DirectNest (a.map ι) (m.map ι) := by
    intro a m
    unfold DirectNest
    rw [live_comap hr]
    rfl
  constructor
  · intro hn
    induction hn with
    | single hd => exact .single ((direct _ _).mp hd)
    | tail _ hd ih => exact .tail ih ((direct _ _).mp hd)
  · suffices ∀ m, F.Nests (p.map ι) m → ∀ n : Option B', n.map ι = m →
        (F.comap ι hι).Nests p n from fun hn => this _ hn n rfl
    intro m hn
    induction hn with
    | single hd =>
      rintro n rfl
      exact .single ((direct _ _).mpr hd)
    | tail _ hd ih =>
      rintro n rfl
      obtain ⟨a, rfl⟩ := lift_node hr (reach_nester h (reach_image hr n) (.single hd))
      exact .tail (ih a rfl) ((direct _ _).mpr hd)

/-- (N2′) Pruning commutes with selecting the parent of a reachable block. -/
theorem nestingTree_comap (hr : ∀ b, F.Reach (some b) ↔ ∃ i, ι i = b)
    (h : F.live none ⊆ F.inp) (b : B') :
    ((F.comap ι hι).nestingTree b).map ι = F.nestingTree (ι b) := by
  have hb := (hr _).mpr ⟨b, rfl⟩
  have hp := nestingTree_parent (reach_comap (hι := hι) hr b)
  apply nestParent_unique h hb _ (nestingTree_parent hb)
  constructor
  · rcases hp.1 with eq | hn
    · exact .inl (congrArg (Option.map ι) eq)
    · exact .inr ((nests_comap_iff hr h _ _).mp hn)
  · intro q hq
    obtain ⟨a, rfl⟩ := lift_node hr (reach_nester h hb hq)
    rcases hp.2 a ((nests_comap_iff hr h a (some b)).mpr hq) with eq | hn
    · exact .inl (congrArg (Option.map ι) eq)
    · exact .inr ((nests_comap_iff hr h _ _).mp hn)

/-- (N2′) Even cycles of nesting among discarded blocks are harmless. -/
theorem nesting_comap (hr : ∀ b, F.Reach (some b) ↔ ∃ i, ι i = b)
    (hf : F.UseFresh) (h : F.live none ⊆ F.inp) (hc : F.Consistent) :
    (F.comap ι hι).UseFresh ∧ (F.comap ι hι).Nesting := by
  refine ⟨fun n => hf (n.map ι), (nesting_iff (reach_comap hr)).mpr ⟨?_, ?_, ?_⟩⟩
  · rw [live_comap hr]
    exact h
  · intro n x hx
    rcases hc.var _ x hx with hi | ⟨p, hb⟩
    · exact .inl hi
    have hn : F.Nests p (n.map ι) := .single ⟨x, hb, .here hx (hf _ x hx)⟩
    obtain ⟨a, rfl⟩ := lift_node hr (reach_nester h (reach_image hr n) hn)
    exact .inr ⟨a, hb⟩
  · intro n y hy
    rcases hc.label _ y hy with he | ⟨i, rfl⟩
    · exact .inl he
    obtain ⟨j, rfl⟩ := (hr i).mp ((reach_image hr n).edge hy)
    exact .inr ⟨j, rfl⟩

/-- (N2′) Condition (N) and a derivation on precisely the reachable part. -/
theorem reachableFlow_derives [Finite B] (hf : F.UseFresh) (h : F.Nesting) :
    F.reachableFlow.Nesting ∧ F.reachableFlow.Derives F.reachableFlow.nestingTree := by
  have hr : ∀ b, F.Reach (some b) ↔ ∃ i : {b // F.Reach (some b)}, i.val = b :=
    fun b => ⟨fun hb => ⟨⟨b, hb⟩, rfl⟩, fun ⟨i, hi⟩ => hi ▸ i.property⟩
  obtain ⟨hf', hn⟩ := nesting_comap (hι := Subtype.val_injective) hr hf h.entry h.consistent
  exact ⟨hn, (nestingTree_isDer hf' hn (reach_comap hr)).derives⟩

end SSA.Ord.Flow.Proofs
