module

public import Silmaril.Calculi.Forth.ForspBridge.Views.Defs
public import Silmaril.Calculi.Forth.ForspBridge.Institution.Thms
public import Silmaril.Calculi.Forth.Institution.Languages.Thms
public import Silmaril.Calculi.Forth.Institution.Observed.Thms

public section
namespace Silmaril.Calculi.Forth.ForspBridge.Proofs
open Institution (System finite)

variable {X : Vocabulary} (M : Model X) {I O : Type} {Z : System → Type*}
variable (v : ∀ t : System, finite.Result t → Z t → Prop) (pack : Z M.guest.target → I × O)

theorem projected (ws : List X.alphabet.Word) :
    (M.projectHost (v M.guest.target) pack).behavior (program ws) =
      pack '' M.guest.behavior (finite.project v) ws := by
  have same (s : M.guest.target.Store) (r : M.guest.target.Reply) :
      (s, r) ∈ M.host.behavior (program ws) ↔ (s, r) ∈ M.guest.behavior finite ws :=
    Set.ext_iff.mp (M.behavior_eq ws) _
  ext ⟨i, o⟩
  constructor
  · rintro ⟨st, y, _, run, s, r, z, input, output, view, enc⟩
    exact ⟨z, ⟨(s, r), (same s r).mp ⟨st, y, input, run, output⟩, view⟩, enc⟩
  · rintro ⟨z, ⟨⟨s, r⟩, run, view⟩, enc⟩
    obtain ⟨st, y, input, hr, output⟩ := (same s r).mpr run
    exact ⟨st, y, ⟨s, input⟩, hr, s, r, z, input, output, view, enc⟩

open CategoryTheory

theorem projectedReduct {Y : Vocabulary} (σ : Y ⟶ X) :
    (M.reduct σ).projectHost (v M.guest.target) pack =
      (M.projectHost (v M.guest.target) pack).reduct (signatures.map σ) := by
  unfold Model.projectHost Model.host Model.reduct ForspCategory.Model.reduct Institution.Model.reduct
  dsimp only
  rw [liftNames_comp σ.val M.guest.names σ.property M.injective]
  rfl

end Silmaril.Calculi.Forth.ForspBridge.Proofs
