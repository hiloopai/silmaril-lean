module

import Silmaril.Logic.Lem.Recursion.Examples.Defs
import Silmaril.Logic.Lem.Recursion.Reify.Thms
meta import Silmaril.Logic.Lem.Recursion.Examples.Defs
meta import Silmaril.Logic.Lem.Recursion.Reify.Thms

/-! # Calls, binder shifts, escaping functions and type instantiations -/

namespace Silmaril.Logic.Lem.Recursion.Reify.Tests

open Core Examples

private def predCall : Term (n := 0) (Data.fragment.sum paritySig.fragment) (one .nat) .bool :=
  paritySig.apply 1 (.var 0)

private def twoCalls : Term (n := 0) (Data.fragment.sum paritySig.fragment) (one .nat) .bool :=
  predCall.letIn (paritySig.apply 0 (.var 1))

#guard (reify twoCalls).any fun r => r.val.structural (fun _ => true)
#guard !(reify (F := Data.fragment) ((paritySig.function (Γ := one .nat) 1).map Hom.right)).isSome

private def extra : Term (n := 0) (Data.fragment.sum loopSig.fragment) (one .nat) .nat :=
  loopSig.apply 0 (.app Data.succ (.var 0))

-- Recognizing an equation is independent of certifying its termination.
#guard (reify extra).any fun r => !r.val.structural (fun _ => true)

private def hidden : Term (n := 0) (Data.fragment.sum loopSig.fragment) (one .nat) .nat :=
  .app (Data.succ.map Hom.left) extra

#guard !(reify hidden).isSome

open Suffix in
private def count : Term (builtins.sum sig.fragment) (one (.list elem)) .nat :=
  sig.apply 1 (.var 0)

#guard (reify count).isSome

open Suffix in
private def changed : Ref (builtins.sum sig.fragment) 1 :=
  ⟨sig.scheme 1, .inr (.fn 1), fun _ => .bool⟩

#guard !(Reify.member changed).isSome

end Silmaril.Logic.Lem.Recursion.Reify.Tests
