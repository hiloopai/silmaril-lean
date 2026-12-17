module

public import Silmaril.SSA.CASMany.Step.Thms

public section
namespace SSA.CASMany.Proofs

open RAV
variable {A : Type} [DecidableEq A] {s : Finset (Thr A)} {l : A} {σ : Pool A} {t : ℕ}

theorem roster_iff :
    Roster l s (initial s) σ ↔ σ.threads = s ∧
      ∀ i ∈ s, σ.tree i = some (Tree.forget (Atomic.incr (Atomic.CASUse.IFml A) l)) := by
  have eq (i) (hi : i ∈ s) :
      (initial s).code l i = Tree.forget (Atomic.incr (Atomic.CASUse.IFml A) l) := by
    rw [Tally.code, ite_eq_left (show i ∈ (initial s).pending from hi)]
    rfl
  exact ⟨fun h => ⟨h.threads, fun i hi => (h.tree i hi).trans (congrArg some (eq i hi))⟩,
    fun h => ⟨h.1, fun i hi => (h.2 i hi).trans (congrArg some (eq i hi).symm)⟩⟩

theorem init_ra (frame : Mem A) {V : Views A} {P : RA.View A} (hs : Roster l s (initial s) σ)
    (ht : 0 < t) (pub : P.ts l = t) (seen : ∀ i ∈ s, (V.view i).ts l = t) :
    RState l s t frame (initial s) (σ, V) (frame.insert l ⟨Hist.one t ht (.num 0, P)⟩) := by
  refine ⟨hs, ?_, _, rfl, Numbered.one ht pub⟩
  intro i hi
  simpa [initial, Tally.offset, hi] using seen i hi

theorem frame_values {H : Hist A} {k : ℕ} (log : Numbered l t k H) (frame : Mem A) :
    erase (frame.insert l ⟨H⟩) = (erase frame).set l (.num k) ∧
      ∀ a ≠ l, (frame.insert l ⟨H⟩).val a = frame.val a := by
  rw [erase_insert, log.latest.1]
  exact ⟨rfl, fun _ h => FMap.val_insert_of_ne frame h _⟩

end SSA.CASMany.Proofs
