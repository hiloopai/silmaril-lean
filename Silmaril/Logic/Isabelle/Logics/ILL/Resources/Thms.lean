module

public import Silmaril.Logic.Isabelle.Logics.ILL.Resources.Defs
import Silmaril.Proofs.Logic.Isabelle.Logics.ILL.Resources.Soundness
import Silmaril.Proofs.Logic.Isabelle.Logics.ILL.Resources.Comparison

/-! # Soundness and the boundary of the separation-logic interpretation -/

public section

namespace Silmaril.Logic.Isabelle.Logics.ILL

theorem locallySound : restricted.LocallySound sat :=
  Silmaril.Proofs.Logic.Isabelle.Logics.ILL.locallySound

theorem assertion_denote (m : Model) (a : Formula) :
    (assertion a).denote m = denote m a :=
  Silmaril.Proofs.Logic.Isabelle.Logics.ILL.assertion_denote m a

theorem antecedent_denote (m : Model) (g : Context) :
    (antecedent g).denote m = pack m g :=
  Silmaril.Proofs.Logic.Isabelle.Logics.ILL.antecedent_denote m g

theorem sat_iff (m : Model) (j : Judgment) :
    sat m j ↔ ∀ s ∈ obligations j, (Separation.baseInstitution.obj signature).Sat m s :=
  Silmaril.Proofs.Logic.Isabelle.Logics.ILL.sat_iff m j

/-- The empty context denotes the unit, even in a one-element resource model. -/
theorem no_resource_model (m : Model) : ¬ sat m (.seq [] .zero) :=
  Silmaril.Proofs.Logic.Isabelle.Logics.ILL.no_resource_model m

theorem released_unsound : ¬ system.LocallySound sat :=
  fun h => no_resource_model tokens (Consequence.DerivationSystem.derives_soundFor h _ _
    (arbitrary_sequent [] .zero) tokens (by simp [Consequence.listSat]))

theorem token_counterexamples :
    ¬ sat tokens (.seq [.atom 1] (.tens (.atom 1) (.atom 1))) ∧
    ¬ sat tokens (.seq [.atom 1, .atom 1] (.atom 1)) :=
  Silmaril.Proofs.Logic.Isabelle.Logics.ILL.token_counterexamples

theorem refute {j : Judgment} {m : Model} (h : ¬ sat m j) : ¬ restricted.derives [] j :=
  fun d => h (Consequence.DerivationSystem.derives_soundFor locallySound _ _ d m
    (by simp [Consequence.listSat]))

theorem cannot_duplicate : ¬ restricted.derives [] (.seq [.atom 1] (.tens (.atom 1) (.atom 1))) :=
  refute token_counterexamples.1

theorem cannot_discard : ¬ restricted.derives [] (.seq [.atom 1, .atom 1] (.atom 1)) :=
  refute token_counterexamples.2

end Silmaril.Logic.Isabelle.Logics.ILL
