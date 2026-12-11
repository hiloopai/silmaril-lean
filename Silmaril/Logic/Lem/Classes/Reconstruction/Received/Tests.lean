module

import Silmaril.Logic.Lem.Classes.Reconstruction.Received.Read
import Silmaril.Logic.Lem.Shallow.Targets
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # Same Core receiver type, different source dictionaries -/

namespace Silmaril.Logic.Lem.Classes.Reconstruction.Received.Tests
open Core Elaboration Lem.Reconstruction.Expression
open scoped Shallow
set_option maxRecDepth 60000

private def src := lem_files% ["check.lem" => "
class (Tag 'a) val tag : 'a -> bool end
instance forall 'a 'b. (Tag ('a * 'b)) let tag x = false end
instance forall 'a 'b 'c. (Tag ('a * 'b * 'c)) let tag x = true end
val three : ((bool * bool * bool) -> bool) -> bool
let three f = f (true,false,true)
val two : ((bool * (bool * bool)) -> bool) -> bool
let two f = f (true,(false,true))
let yes = three (tag)
let no = two tag"]

private def name (flat : Bool) := if flat then "yes" else "no"

private def callback : Ty 0 := .arr (.prod .bool (.prod .bool .bool)) .bool

private def parts {t ss} (proj : Standard.Linked t ss) (flat : Bool) :
    Option (Term proj.development.world.frag Fin.elim0 (.arr callback .bool) ×
      Term proj.development.world.frag Fin.elim0 callback) := do
  let some v := Shallow.value? proj.development ["Check", name flat] ⟨0, .bool⟩ | none
  if h : (proj.development.world.bodyAt v.key).isSome then
    let some x := Read.argument? callback (v.saved h) | none
    some (x.fn, x.arg)
  else none

private def read (isa flat supplied : Bool) : Option Bool := do
  let proj := src.standard (if isa then .isabelle else .hol) (by cases isa <;> lem_rfl)
  let b := proj.development
  let w := b.world
  let (ns, rhs) ← b.files.jobs.findSome? fun
    | .install s d _ => do
      let (x, e) ← Adapter.binding d.val
      guard (x.val == name flat)
      return (s.visible, e)
    | _ => none
  let log := proj.prepared.classes.readNotes (w := w) b.files.extension.rules_eq
  let ctx := (Adapter.inventory log ns).context
  let some fn := parts proj flat | none
  let some arg := parts proj supplied | none
  let term := fn.1.app arg.2
  let some a := Read.read w ns code ready (proposer w ctx ns (ps := []) 12).step 12 [] Fin.elim0 rhs.val term | none
  let _ := w.types
  return a.tree.denote w.runtime Fin.elim0
    (meaning (ps := []) (ctx := ctx) (ns := ns) w.runtime Fin.elim0) (fun i => i.elim0)

-- Keep the exact receiver and swap only the operand. Both crossovers
-- are well typed in Core. The grouped source rule rejects both.
private theorem matched (isa flat : Bool) : read isa flat flat = some flat := by
  cases isa <;> cases flat <;> lem_rfl

private theorem swapped (isa flat : Bool) : read isa flat (!flat) = none := by
  cases isa <;> cases flat <;> lem_rfl

end Silmaril.Logic.Lem.Classes.Reconstruction.Received.Tests
