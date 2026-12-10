module

public import Silmaril.Calculi.ForspCategory.Defs
public import Silmaril.Calculi.ForspTyped.Partial.Thms

public section
namespace Silmaril.Calculi.ForspCategory.Proofs

open Forsp ForspTyped

variable {S D P W : Type}

theorem seq_mono {f f' g g' : Partial.Transformer S D P W}
    (hf : ∀ st r, f st r → f' st r) (hg : ∀ st r, g st r → g' st r)
    (st : ListStore S D P W) (r : Partial.Outcome S D P W) :
    Partial.seq f g st r → Partial.seq f' g' st r := by
  rintro ⟨mid, left, right⟩
  refine ⟨mid, hf _ _ left, ?_⟩
  cases mid with
  | ok t => exact hg t r right
  | error _ => exact right

theorem runs_append_iff [DecidableEq S] (rules : Rules S W) (spec : PrimSpec S D P W)
    (f : Program rules.quote D P) (xs : List (Obj S D P))
    (st : ListStore S D P W) (r : Partial.Outcome S D P W) :
    (∃ n, Runs rules spec n ⟨.code (.list (f.val ++ xs)), st, []⟩ (Partial.result r)) ↔
      (∃ t, (∃ n, Runs rules spec n (f.start st) (.done t)) ∧
        (∃ m, Runs rules spec m ⟨.code (.list xs), t, []⟩ (Partial.result r))) ∨
      (∃ e t, r = .error (e, t) ∧ ∃ n, Runs rules spec n (f.start st) (.error e t)) := by
  rw [← Partial.adequacy, Partial.denote_append f.property]
  constructor
  · rintro ⟨mid, left, right⟩
    cases mid with
    | ok t =>
      exact .inl ⟨t, Partial.adequacy.mp left, Partial.adequacy.mp right⟩
    | error err =>
      exact .inr ⟨err.1, err.2, right, Partial.adequacy.mp left⟩
  · rintro (⟨t, left, right⟩ | ⟨e, t, eq, left⟩)
    · exact ⟨.ok t, Partial.adequacy.mpr left, Partial.adequacy.mpr right⟩
    · exact ⟨.error (e, t), Partial.adequacy.mpr left, eq⟩

end Silmaril.Calculi.ForspCategory.Proofs
