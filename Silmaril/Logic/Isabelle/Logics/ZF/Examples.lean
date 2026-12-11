module

public import Silmaril.Logic.Isabelle.Logics.ZF.Thms
import Silmaril.Proofs.Logic.Isabelle.Logics.ZF.Examples

/-! # Infinity separates ZF from FOL. The replacement premise cannot be dropped. -/

public section

namespace Silmaril.Logic.Isabelle.Logics.ZF

theorem inhabited_infinite : system.derives [] ⟨0, [], .ex (mem (.var 0) inf)⟩ :=
  Proofs.Logic.Isabelle.Logics.ZF.Examples.inhabited_infinite

theorem not_fol_inhabited_infinite : ¬ FOL.system.derives [] ⟨0, [], .ex (mem (.var 0) inf)⟩ :=
  Proofs.Logic.Isabelle.Logics.ZF.Examples.not_fol_inhabited_infinite

theorem guarded {k l} (a b : FOL.Term k) (P : FOL.Formula (l + 2)) (σ : Fin l → FOL.Term k) :
    system.derives [] ⟨k, [], (functional a P σ).imp (replacement a b P σ)⟩ :=
  Proofs.Logic.Isabelle.Logics.ZF.Examples.guarded a b P σ

theorem not_unguarded :
    let P : FOL.Formula 2 := .eq (.var 0) (.var 0)
    ¬ system.derives [] ⟨0, [], replacement inf (primReplace inf P ![]) P ![]⟩ :=
  Proofs.Logic.Isabelle.Logics.ZF.Examples.not_unguarded

theorem fol_lt_axioms : FOL.axioms < axioms := by
  refine lt_of_le_of_ne fol_le_axioms fun e => not_fol_inhabited_infinite ((FOL.derives_iff [] _).2 ?_)
  rw [e]
  exact (derives_iff [] _).1 inhabited_infinite

end Silmaril.Logic.Isabelle.Logics.ZF
