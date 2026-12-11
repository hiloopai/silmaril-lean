module

public import Silmaril.Proofs.Calculi.ForspITree.Layer

/-!
# A visible root has a finite silent prefix

The iteration equation alone admits arbitrary solutions on silent loops.
The library's normalization theorem supplies a finite derivation in Part
whenever the root is defined.
-/

@[expose] public section
namespace Silmaril.Calculi.ForspITree.Proofs
open Forsp Elgot

variable {S D P W : Type} [DecidableEq S] {g : Rules S W}
variable {c d : ListConfig S D P W}

abbrev Silent (g : Rules S W) := Relation.ReflTransGen (Quiet (D := D) (P := P) g)

theorem Silent.tree (h : Silent g c d) : denote g c = denote g d := by
  induction h with
  | refl => rfl
  | tail _ h ih => exact ih.trans (Local.tree h)

theorem Silent.runs (h : Silent g c d) (spec : PrimSpec S D P W) :
    ∃ i, Runs g spec i c (.more d) := by
  induction h with
  | refl => exact ⟨0, .zero⟩
  | tail _ h ih =>
    obtain ⟨i, hi⟩ := ih
    exact ⟨_, hi.append ((h.2 spec _).mpr rfl).single⟩

private theorem quietStep (h : Quiet g c d) :
    ITree.normalizeStep (body g) (body g c) = Part.some (.inr (body g d)) := by
  simp [ITree.normalizeStep, h.1, classify]

private theorem normalizes {t u}
    (hr : Elgot.Part.Runs (ITree.normalizeStep (body (D := D) (P := P) g)) t u)
    (ht : t = body g c) : ∃ d, Silent g c d ∧ Ready g d := by
  induction hr generalizing c with
  | done he =>
    rcases readyOrQuiet g c with hv | ⟨d, hq⟩
    · exact ⟨c, .refl, hv⟩
    · simp [ht, quietStep hq] at he
  | more he _ ih =>
    rcases readyOrQuiet g c with hv | ⟨d, hq⟩
    · exact ⟨c, .refl, hv⟩
    · simp only [ht, quietStep hq, Part.mem_some_iff, Sum.inr.injEq] at he
      obtain ⟨f, path, hf⟩ := ih he
      exact ⟨f, path.head hq, hf⟩

theorem front (h : denote g c ≠ ITree.diverge) : ∃ d, Silent g c d ∧ Ready g d := by
  have he : ITree.out (denote g c) ≠ Part.none := fun he =>
    h ((ITree.out_eq_none_iff _).mp he)
  obtain ⟨u, hu⟩ := Part.ne_none_iff.mp he
  change ITree.out (Elgot.iter (body g) c) = _ at hu
  rw [ITree.out_iterate] at hu
  exact normalizes ((Elgot.Part.mem_iter_iff _ _ u).mp (by rw [hu]; simp)) rfl

end Silmaril.Calculi.ForspITree.Proofs
