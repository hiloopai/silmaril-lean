module

-- `import all`: the pinned test modules keep their declarations module-private.
import all Silmaril.Prototypes.Covalence.Hydrogen.SelfEditTest
import all Silmaril.Prototypes.Covalence.Hydrogen.SelfEdit.ConservativeTest

/-! Probe only; not a Silmaril file. Prints the axioms of the pinned self-edit results and of
named copies of pinned `example`s (statement and proof copied verbatim from the pinned files). -/

open Silmaril.Prototypes.Covalence.Hydrogen.SelfEdit

#print axioms Model.upgrade_binds
#print axioms Model.Install.preserves
#print axioms Model.Installs.preserves
#print axioms Model.Installs.accepted_meaning
#print axioms Model.Installs.prefix_accepted_meaning
#print axioms Model.FixedTheoryInstalls.accepted_original_meaning
#print axioms Model.ConservativeInstalls.accepted_original_meaning
#print axioms Model.ConservativeInstalls.prior_accepted_meaning
#print axioms Model.Install.conservative
#print axioms Model.Installs.conservative

namespace SuccessorProbe.SelfEditTest
open Silmaril.Prototypes.Covalence.Hydrogen.SelfEdit.Test

#print axioms good_sound
#print axioms adequate
#print axioms initial_safe
#print axioms history

/-- Named copy of the pinned SelfEditTest example: the chain theorem at the third epoch. -/
theorem third_safe : model.Safe third := history.preserves model adequate initial_safe

/-- Named copy: no accepted false arithmetic conclusion at the third epoch. -/
theorem third_rejects_false : ¬ model.accepts third (.equation 0 1) () := by
  intro accepted
  have impossible := history.accepted_meaning model adequate initial_safe accepted
  exact Nat.zero_ne_one impossible

/-- Named copy of the malicious-successor example: the old checker rejects the upgrade. -/
theorem malicious_not_installed : ¬ model.Install second malicious := by
  intro step
  cases step with
  | certified certificate accepted => cases certificate; exact Bool.noConfusion accepted

/-- Named copy: the malicious candidate's own checker is unsound. -/
theorem malicious_unsound : ¬ model.Sound malicious := by
  intro sound
  have impossible := sound (.equation 0 1) () (by rfl)
  exact Nat.zero_ne_one impossible

#print axioms third_safe
#print axioms third_rejects_false
#print axioms malicious_not_installed
#print axioms malicious_unsound

end SuccessorProbe.SelfEditTest

namespace SuccessorProbe.ConservativeTest
open Silmaril.Prototypes.Covalence.Hydrogen.SelfEdit.ConservativeTest

#print axioms conservative_adequate
#print axioms conservative_history
#print axioms not_permissive
#print axioms not_downgrade

/-- Named copy: the guarded policy rejects the permissive candidate before installation. -/
theorem guarded_rejects_permissive : ¬ (model true).Install initial permissive := by
  intro step
  cases step with
  | certified certificate accepted => cases certificate; exact Bool.noConfusion accepted

/-- Named copy: the guarded policy rejects the downgrade candidate before installation. -/
theorem guarded_rejects_downgrade : ¬ (model true).Install initial downgrade := by
  intro step
  cases step with
  | certified certificate accepted => cases certificate; exact Bool.noConfusion accepted

#print axioms guarded_rejects_permissive
#print axioms guarded_rejects_downgrade

end SuccessorProbe.ConservativeTest
