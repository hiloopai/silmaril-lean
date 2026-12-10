module

public import Silmaril.Logic.Lem.Library.Lists.Fold.Thms
import Silmaril.Logic.Lem.Recursion.Spine.Tests
meta import Silmaril.Logic.Lem.Library.Lists.Fold.Defs
meta import Silmaril.Logic.Lem.Recursion.Spine.Tests

/-! # Check the actual steps produced by the recursive source policy -/

namespace Silmaril.Logic.Lem.Library.Lists.Fold.Tests
open Core Recursion.Spine Elaboration

private def recognized {F : Fragment} {n : Nat} {a t : Ty n} (d : Fold) (b : Ty n)
    {e : Arms F a t} (q : Compiled e) : Bool :=
  if ht : t = d.ty a b then
    let ⟨_, q'⟩ := ht ▸ (⟨e, q⟩ : Σ v : Arms F a t, Compiled v)
    (d.certify q').isSome
  else false

public def inspectFold (t : Surface.Target) (lib x : String) (d : Fold) : Option Bool := do
  let f ← (Surface.parseFileNamed "list.lem" lib).toOption
  let spec ← f.decls.findSome? fun decl => match decl.val with
    | .spec name _ ty => if name.val == x then some ty else none
    | _ => none
  let binding ← f.decls.findSome? fun decl => match decl.val with
    | .value (.recursive ts [b]) => if selected t ts && Recursion.Source.name b == x then some b else none
    | _ => none
  let s : Scope := {path := ["List"], visible := .mk [] [] []}
  let sig ← (signatureIn s.visible lib.length spec).toOption
  let w := World.start (Recursion.Source.policy t) TypeModel.unit
  let ⟨o, q⟩ ← (lower w (s.specify x none sig.val) lib.length binding).toOption
  let .arr _ (.arr b _) := o.sig.result | none
  return recognized d b q

#guard [Surface.Target.hol, .isabelle].all fun t =>
  inspectFold t Recursion.Spine.Tests.library "foldr" .right == some true &&
  inspectFold t Recursion.Spine.Tests.library "foldl" .left == some true

-- Still well-typed and structurally decreasing, but discards the head.
#guard inspectFold .hol (Recursion.Spine.Tests.library.replace "f x (foldr f b xs)" "foldr f b xs")
  "foldr" .right == some false

end Silmaril.Logic.Lem.Library.Lists.Fold.Tests
