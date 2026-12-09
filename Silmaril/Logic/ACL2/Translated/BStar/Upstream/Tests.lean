module

import Silmaril.Logic.ACL2.Translated.BStar.Upstream.Thms
import Mathlib.Tactic.NormNum

namespace Silmaril.Logic.ACL2.Translated.BStar.Upstream

open Standard Source

private def M : Interpretation Signature.empty := fun _ _ => Object.nil

/-- Evaluate a lowered body with formals bound to the arguments in order. -/
private def run (formals : List Name) (body : Raw) (args : List Object) : Option Object :=
  (lower Signature.empty formals body).map
    (·.eval M (named (fun name => ((formals.zip args).lookup name).getD .nil) formals))

private theorem add_three_four : (Object.integer 3).binaryAdd (.integer 4) = .integer 7 := by
  simp only [Object.binaryAdd, Object.integer, Object.real, Object.imag, Object.ofParts]
  norm_num

private theorem add_three_list (a : Object) :
    (Object.integer 3).binaryAdd (.cons a .nil) = .integer 3 := by
  simp [Object.binaryAdd, Object.integer, Object.real, Object.imag, Object.ofParts]

-- Each of ACL2's own observations, evaluated through the exported translated body.
example : observations.map (·.1) = ["bind", "whenReturn", "whenReturn", "shadow", "shadow"] := rfl

example : run bindFormals bindBody (observations[0]'(by decide)).2.1 =
    some (observations[0]'(by decide)).2.2 := by
  rw [show run bindFormals bindBody (observations[0]'(by decide)).2.1 = some (.cons
      (.cons ((Object.integer 3).binaryAdd (.cons (.symbol ((Symbol.ofName? ⟨"ACL2", "A"⟩).get
        (by decide))) .nil)) (.integer 3))
      (.cons (.symbol ((Symbol.ofName? ⟨"ACL2", "A"⟩).get (by decide))) .nil)) from rfl,
    add_three_list]
  rfl

example : run whenReturnFormals whenReturnBody (observations[1]'(by decide)).2.1 =
    some (observations[1]'(by decide)).2.2 := by
  rw [show run whenReturnFormals whenReturnBody (observations[1]'(by decide)).2.1 =
    some ((Object.integer 3).binaryAdd (.integer 4)) from rfl, add_three_four]
  rfl

example : run whenReturnFormals whenReturnBody (observations[2]'(by decide)).2.1 =
    some (observations[2]'(by decide)).2.2 := by
  rw [show run whenReturnFormals whenReturnBody (observations[2]'(by decide)).2.1 =
    some (.cons (.cons ((Object.integer 3).binaryAdd (.integer 4)) (.cons .nil .nil)) (.integer 3))
    from rfl, add_three_four]
  rfl

example : run shadowFormals shadowBody (observations[3]'(by decide)).2.1 =
    some (observations[3]'(by decide)).2.2 := rfl

example : run shadowFormals shadowBody (observations[4]'(by decide)).2.1 =
    some (observations[4]'(by decide)).2.2 := rfl

#print axioms bind_agrees
#print axioms whenReturn_agrees
#print axioms shadow_agrees
#print axioms bind_elaborate
#print axioms whenReturn_elaborate
#print axioms shadow_elaborate

end Silmaril.Logic.ACL2.Translated.BStar.Upstream
