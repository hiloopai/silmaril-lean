module

public import Silmaril.Proofs.SSA.OfferNI.Boundary
import Silmaril.SSA.KrishnaswamiPermRuns.Thread.EffRSmul.Thms

/-! A test may remember every publicly available name. The second
component of its state is local memory, never a resource in the pool. -/

@[expose] public section

namespace SSA.Pool.OfferNI.Proofs
open _root_.SSA Nom SepAlg Pool RoundNames RoundNames.Receipt RoundNames.PayloadSwap
open PoolTraces.History
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {X : Type} [Nominal A X]
  {S : ActSig} [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S (Heap A)} {E : Env A (Heap A) (Std.Fml A) X}

def test (A X : Type) [DecidableEq A] [Infinite A] [Nominal A X] :
    Env A (Heap A) (Std.Fml A) X where
  Q := Payload A × Heap A
  part q := q.1
  move q B N l _ u := B ⊆ N ∧ l.made ⊆ B ∧
    Supports (↑(supp q ∪ B ∪ l.given) : Set A) u ∧ Supports (↑(supp q ∪ B ∪ l.given) : Set A) l

instance : MulAction (FinPerm A) (test A X).Q := inferInstanceAs (MulAction _ (Payload A × Heap A))

theorem named (D : Finset A) : (test A X).Named D := by
  refine ⟨fun _ _ _ => rfl, ?_, fun _ _ _ _ _ _ h => h.1, ?_, fun _ _ _ _ _ _ h => h.2.1⟩
  · intro π _ q B N l _ u h
    change Payload A × Heap A at q u
    obtain ⟨known, fresh, state, label⟩ := h
    have eq : supp (π • q) ∪ B.map π.toEmbedding ∪ (π • l).given =
        (supp q ∪ B ∪ l.given).map π.toEmbedding := by
      rw [Finset.map_union, Finset.map_union, map_supp, MvLbl.given_smul]
    refine ⟨Finset.map_subset_map.mpr known, ?_, ?_, ?_⟩
    · rw [MvLbl.made_smul]; exact Finset.map_subset_map.mpr fresh
    · exact supports_mono eq.superset (supports_map_smul π state)
    · exact supports_mono eq.superset (supports_map_smul π label)
  · intro s q B N l _ u _ suppQ h
    change Payload A × Heap A at q u
    have sub : supp q ∪ B ∪ l.given ⊆ s ∪ B ∪ l.given :=
      Finset.union_subset_union_left (Finset.union_subset_union_left (supports_iff_supp.mp suppQ))
    exact ⟨supports_mono sub h.2.2.1, supports_mono sub h.2.2.2⟩

def memory (s : Finset A) : Heap A := ⟨s, fun a => if a ∈ s then some (.num 0) else none, by simp⟩

theorem supp_memory (s : Finset A) : supp (𝔸 := A) (memory s) = s := by
  rw [Heap.supp_eq]
  ext a
  simp [memory, Heap.rng]
  intro x hx; simp [hx]

def cursor (s : Finset A) (g : Payload A) : (test A X).Q := (g, memory s)

theorem supported_cursor {g : Payload A} {s : Finset A} (h : supp g ⊆ s) :
    Supports (↑s : Set A) (cursor (X := X) s g) :=
  supports_pair (supports_iff_supp.mpr h) (supports_iff_supp.mpr (by rw [supp_memory]))

theorem read {s u B N : Finset A} {l : MvLbl A (Heap A) (Std.Fml A) X} {g g' : Payload A}
    (known : B ⊆ N) (fresh : l.made ⊆ B) (next : u ⊆ s ∪ B ∪ l.given)
    (frame : supp g' ⊆ u) (label : l.names ⊆ u) :
    (test A X).move (cursor s g) B N l false (cursor u g') := by
  have sub : u ⊆ supp (g, memory s) ∪ B ∪ l.given := by
    rw [supp_prod, supp_memory]
    exact next.trans (Finset.union_subset_union_left (Finset.union_subset_union_left Finset.subset_union_right))
  exact ⟨known, fresh, supports_mono sub (supported_cursor frame), MvLbl.supports_iff.mpr (label.trans sub)⟩

end SSA.Pool.OfferNI.Proofs
