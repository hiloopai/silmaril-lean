module

import Silmaril.Logic.Lem.Inference.Unify.Thms
meta import Silmaril.Logic.Lem.Inference.Unify.Defs

/-! # Rigid identities, occurs checks and substitution composition -/

namespace Silmaril.Logic.Lem.Inference

private abbrev Head := List String × Nat
private abbrev T := Mono (Prod.snd : Head → Nat)

private def atom (path : List String) : T := .con (path, 0) Fin.elim0

private def box (t : T) : T := .con (["box"], 1) (fun _ => t)

private def triple (a b c : T) : T :=
  .con (["triple"], 3) (Fin.cases a (Fin.cases b (fun _ => c)))

private def succeeds (cs : List (T × T)) : Bool := (solve cs).isSome

#guard succeeds []
#guard succeeds [(.var 90000, .var 90000)]
#guard !succeeds [(atom ["A", "t"], atom ["B", "t"])]
#guard !succeeds [(atom ["box"], box (.var 1))]
#guard !succeeds [(box (.var 3), .var 3)]
#guard !succeeds [(.var 0, .var 1), (.var 1, box (.var 0))]
#guard !succeeds [(triple (.var 0) (.var 1) (.var 0),
                   triple (atom ["a"]) (.var 1) (atom ["b"]))]

private def chain : List (T × T) :=
  [(box (.var 0), box (.var 1)), (.var 1, box (.var 2)), (.var 2, .var 4)]

#guard (solve chain).map (fun μ => ((μ 0).vars, (μ 2).vars, (μ 7).vars)) ==
  some ([4], [4], [7])

-- Check reduction in the kernel as well as the executable guards above.
example : (Unify.sharedLoop 0 chain).isSome = false := by decide +kernel
example : (solve ([(.var 0, box (.var 0))] : List (T × T))).isSome = false := by decide +kernel
example : (solve chain).map (fun μ => ((μ 0).vars, (μ 2).vars, (μ 7).vars)) =
    some ([4], [4], [7]) := by decide +kernel

end Silmaril.Logic.Lem.Inference
