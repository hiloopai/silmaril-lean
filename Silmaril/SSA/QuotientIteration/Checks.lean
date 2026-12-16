module

import Silmaril.SSA.QuotientIteration.Laws.Thms
import Silmaril.SSA.QuotientIteration.Fork.Thms

/-! # Safe pool operations on Krishnaswami's actual tree and pool quotients -/

namespace Silmaril.SSA.QuotientIteration.Fork

open _root_.SSA Nom PoolBisim PoolBisimCounter
open scoped PoolBisimCounter

-- These different trees really do give one admissible continuation.
example : inc ≠ stay := by
  intro h
  have diff := Tree.node_act_inj (congrArg Subtype.val h)
  cases congrArg ActSig.Act.kind diff

example :
    Arrow.ofTree (fun _ : Unit => inc) (FsTree.adm_const inc) (fun _ => inc_safe) =
      Arrow.ofTree (fun _ : Unit => stay) (FsTree.adm_const stay) (fun _ => stay_safe) :=
  Arrow.ext fun _ => parents_eq

-- A loop with no visible actions still diverges if every round goes right.
private def spin : Arrow M sem Unit (Unit ⊕ Unit) := Arrow.pure Sum.inr FsFun.inr

example : (Arrow.dagger hyp spin).run () = toPool M sem (Tree.fs ℤ (⊥ : Thread)) :=
  Arrow.dagger_pure_right hyp _ FsFun.id ()

-- Even the first exit is an actual return in the old quotient.
private def done : Arrow M sem Unit (Unit ⊕ Unit) := Arrow.pure Sum.inl FsFun.inl

example : (Arrow.dagger hyp done).run () = toPool M sem (FsTree.ret ()) :=
  Arrow.dagger_pure_left hyp _ FsFun.id ()

end Silmaril.SSA.QuotientIteration.Fork
