module

public import Silmaril.Logic.Isabelle.Logics.Computational.Defs

@[expose] public section
namespace Silmaril.Logic.Isabelle.Logics.Computational

/-- A legitimate FOL interpretation that identifies all closed terms. -/
def constantModel : FOL.Model where
  carrier := Bool
  nonempty := ⟨true⟩
  op _ _ := false
  rel _ _ := True

theorem not_fol {j : FOL.Seq} (h : ¬ j.ValidIn constantModel) :
    ¬ (logic.{0} FOL.axioms).Derives Ground.signature ∅ (FOL.sentence j) :=
  fun d => h (FOL.sound ((Ground.derives_empty_iff FOL.system FOL.code j).mpr d)
    constantModel (by simp))

theorem proper {E : Rules} (j : FOL.Seq) (d : (extend E).derives [] j)
    (h : ¬ j.ValidIn constantModel) : FOL.axioms < Ground.axioms (extend E) FOL.code :=
  lt_of_le_of_ne (Ground.axioms_le (inclusion E) (fun _ => rfl))
    fun e => not_fol h (e ▸ (Ground.derives_empty_iff (extend E) FOL.code j).mp d)

end Silmaril.Logic.Isabelle.Logics.Computational
