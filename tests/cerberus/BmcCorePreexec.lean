module

import Silmaril.Cerberus.Bmc.CorePreexec.Thms
import Silmaril.Cerberus.Bmc.PreexecCat.Thms

namespace Silmaril.Tests.Cerberus.BmcCorePreexec

open Silmaril.Cerberus.Bmc
open CorePreexec Preexec PreexecCat Cat

private abbrev V := Bool × Bool
private def leaf (id : ActionId) (pol : Polarity := .pos) : Body V :=
  .action ⟨id, pol, fun _ => true, "lowered action"⟩
private def never : Guard V := fun _ => false
private def choose (l r : Body V) : Body V := .branch Prod.fst (! ·.1) l r
private def noDeps : DependencyCandidates := ⟨[], [], []⟩

private def nested : Body V :=
  .seq .weak never
    (.seq .strong Prod.snd (leaf 10 .neg) (choose (leaf 20) (leaf 30 .neg)))
    (leaf 90)
private def nestedP : Preexecution V := (nested.sourceInput noDeps).build

-- Strong promotion is visible to the enclosing weak sequence, not written back
-- into the returned actions. Weak leaves the negative right arm unsequenced.
example : generate nested noDeps = some nestedP := rfl
example : nestedP.actions.map Action.polarity = [.neg, .pos, .neg, .pos] := rfl
example : nestedP.po = [(10, 90), (20, 90), (10, 20), (10, 30)] := rfl
example : activeB nestedP (false, false) 20 = false := by decide
example : activeB nestedP (false, false) 30 = true := by decide
example : activeB nestedP (true, false) 20 = true := by decide
example : activeB nestedP (true, true) 20 = false := by decide
example : activeB nestedP (true, true) 10 = true := by decide
example : guardedB nestedP nestedP.po (true, true) 10 20 = false := by decide
example : guardedB nestedP nestedP.po (true, false) 10 20 = true := by decide
example : Active nestedP (true, false) 20 ↔ nested.ActiveAt (true, false) 20 :=
  active_build nested noDeps (true, false) 20
example : generate (choose (leaf 7) (leaf 7)) noDeps = none := rfl

private def fork : Body V :=
  .seq .strong never (choose (leaf 7) (leaf 8))
    (.par (.seq .weak never (leaf 11) (leaf 12)) (.par (leaf 21) (leaf 22)))
private def deps : DependencyCandidates := ⟨[(7, 11), (11, 12), (12, 11)], [], []⟩
private def s : SourceInput V := fork.sourceInput deps
private def p : Preexecution V := s.build

example : generate fork deps = some p := rfl
example : [7, 8, 11, 12, 21, 22].map s.threadOf = [1, 1, 2, 2, 4, 5] := rfl
example : [2, 3, 4, 5].map s.parent = [some 1, some 1, some 3, some 3] := rfl
example : p.initialActions = [] := rfl
example : p.po = [(11, 12)] := rfl
example : p.asw = [(7, 11), (7, 12), (8, 11), (8, 12)] := rfl
example : p.addr = [(11, 12)] := rfl
example : (7, 21) ∈ s.order := by decide
example : (7, 21) ∉ p.asw := by decide

-- Consumer smoke: the inactive branch still contributes a raw parent-child
-- edge, but cannot contribute an active CAT binding endpoint.
private def env : Env (ids p).length := toEnv p (true, false) ⟨fun _ => true, fun _ _ => false,
  fun _ _ _ => false⟩
private def yesArm : Vertex p := actionIndex p 7 (by decide)
private def noArm : Vertex p := actionIndex p 8 (by decide)
private def child : Vertex p := actionIndex p 11 (by decide)
example : env.baseRel .asw noArm child = true := by decide
example : (env.baseRel .asw).guard env.active noArm child = false := by decide
example : (env.baseRel .asw).guard env.active yesArm child = true := by decide

end Silmaril.Tests.Cerberus.BmcCorePreexec
