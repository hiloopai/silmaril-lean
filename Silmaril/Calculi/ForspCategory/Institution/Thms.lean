module

public import Silmaril.Calculi.ForspCategory.Institution.Defs

/-! # Operational meaning and compositionality of Forsp sentences -/

public section
namespace Silmaril.Calculi.ForspCategory.Model

open CategoryTheory Forsp ForspTyped

variable {A : Signature} (M : Model A) (f g : A.Code)

theorem meaning_concrete {S D P W I O : Type} [DecidableEq S] (rules : Rules S W)
    (spec : PrimSpec S D P W) (v : View S D P W I O) (p : Program rules.quote D P) :
    (concrete rules spec v).meaning p = denote rules spec p :=
  congrArg (denote rules spec) (rename_id (A := ⟨S, D, P, rules.quote⟩) p)

theorem meaning_seq : M.meaning (f.seq g) = Partial.seq (M.meaning f) (M.meaning g) := by
  rw [meaning, rename_seq, denote_seq]
  rfl

theorem behavior_iff_runs (i : M.I) (o : M.O) :
    (i, o) ∈ M.behavior f ↔
      ∃ st r, M.view.input i st ∧
        (∃ n, Runs M.rules M.spec n ((rename M.names f).start st) (Partial.result r)) ∧
        M.view.output i st r o :=
  View.observe_iff_runs M.rules M.spec (rename M.names f) M.view i o

theorem sat_eq_iff :
    M.Sat (.eq f g) ↔ M.view.observe (M.meaning f) = M.view.observe (M.meaning g) :=
  ⟨fun h => congrArg (fun b i o => (i, o) ∈ b) h,
    fun h => congrArg (fun (t : M.I → M.O → Prop) => {io : M.I × M.O | t io.1 io.2}) h⟩

/-- Refinement restricts possible observations, with the input held fixed. -/
theorem sat_le_iff :
    M.Sat (.le f g) ↔ ∀ i o, M.view.observe (M.meaning f) i o → M.view.observe (M.meaning g) i o :=
  ⟨fun h i o => @h (i, o), fun h io => h io.1 io.2⟩

theorem full_eq_iff : M.full.Sat (.eq f g) ↔ M.meaning f = M.meaning g := by
  rw [sat_eq_iff]
  change View.full.observe (M.meaning f) = View.full.observe (M.meaning g) ↔ _
  rw [View.full_observe, View.full_observe]

theorem full_le_iff :
    M.full.Sat (.le f g) ↔ ∀ st r, M.meaning f st r → M.meaning g st r := by
  rw [sat_le_iff]
  change (∀ st r, View.full.observe (M.meaning f) st r → View.full.observe (M.meaning g) st r) ↔ _
  rw [View.full_observe, View.full_observe]

theorem full_eq_iff_map : M.full.Sat (.eq f g) ↔ M.functor.map f.arrow = M.functor.map g.arrow :=
  (M.full_eq_iff f g).trans relation_injective.eq_iff.symm

theorem full_eq_iff_project :
    M.full.Sat (.eq f g) ↔
      (project M.rules M.spec).map (rename M.names f).arrow =
        (project M.rules M.spec).map (rename M.names g).arrow :=
  (M.full_eq_iff f g).trans (project_eq_iff M.rules M.spec _ _).symm

/-- Any equation or inclusion in the full model holds under every calling convention. -/
theorem of_full (φ : Sentence A) : M.full.Sat φ → M.Sat φ := by
  cases φ with
  | eq a b => rw [full_eq_iff, sat_eq_iff]; exact congrArg M.view.observe
  | le a b => rw [full_le_iff, sat_le_iff]; exact fun h _ _ => M.view.observe_mono h

theorem full_le_seq {a b a' b' : A.Code}
    (ha : M.full.Sat (.le a a')) (hb : M.full.Sat (.le b b')) :
    M.full.Sat (.le (a.seq b) (a'.seq b')) := by
  rw [full_le_iff, meaning_seq, meaning_seq]
  exact seq_mono ((M.full_le_iff _ _).mp ha) ((M.full_le_iff _ _).mp hb)

end Silmaril.Calculi.ForspCategory.Model
