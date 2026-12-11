module

import all Silmaril.Logic.Lem.CrossTarget.Scheduled.Thms
import all Silmaril.Logic.Lem.Shallow.Standard
meta import Silmaril.Logic.Lem.CrossTarget.Scheduled.Thms
meta import Lean.Util.CollectAxioms

/-! # Original dictionaries, later suppliers and tuple grouping -/

namespace Silmaril.Logic.Lem.CrossTarget.Scheduled.Tests
open Elaboration
open scoped Shallow
set_option maxRecDepth 60000

private def files := lem_files% [
  "base.lem" => "class (Flag 'a) val flag : 'a -> bool end
instance (Flag bool) let flag x = true end",
  "client.lem" => "open import Base
let answer = flag true
val ask : forall 'a. Flag 'a => 'a -> bool
let ask x = flag x",
  "right.lem" => "open import Base
instance (Flag bool) let flag x = false end"]

private def changed {t ss} (d : Spine t ss) : Bool := Id.run do
  let some a := origin? d ["Client", "answer"] | return false
  let .ok o := a.check | return false
  let .ok r := o.update | return false
  if h : a.q.lower = ⟨0, .bool⟩ then
    let s : d.world.frag.Const ⟨0, .bool⟩ := h ▸ a.final
    let b : Body d.world.frag ⟨0, .bool⟩ := h ▸ r.term
    let old : Bool := d.world.runtime _ s Fin.elim0
    let fresh : Bool := @Core.Term.value _ d.world.types _ _ d.world.runtime b Fin.elim0
    return old && !fresh && (o.compare? r).isNone && (o.compare? r 1).isNone &&
      (a.site.updated.lookup ["Client", "ask"]).isNone &&
      (a.site.scope.visible.modules.lookup "Right").isNone && a.site.addedKeys.map List.dropLast == [["Right"]]
  else return false

private def checked {t ss} (d : Spine t ss) (k : Key) : Option (Bool × List Nat × Bool) := do
  let some a := origin? d k | none
  let .ok o := a.check | none
  let .ok r := o.update | none
  guard (o.compare? r).isSome
  return (o.body.mixed, a.q.needs.map (·.param.val), o.source.group.toOption.join.isSome)

private def h := Spine.standard (lem_standard% files .hol)
private def i := Spine.standard (lem_standard% files .isabelle)

private theorem hol_changed : changed h := by lem_rfl
private theorem isa_changed : changed i := by lem_rfl
private theorem local_kept : checked h ["Client", "ask"] = some (false, [0], false) := by lem_rfl

private def tuples := lem_files% [
  "p.lem" => "class (Rel 'a) val test : 'a -> 'a -> bool end
instance forall 'a 'b. Rel 'b, Rel 'a => (Rel ('a * 'b))
  let test = fun (x,y) (u,v) -> test x u
end
let rel (a,b,c) (d,e,f) = test (a,(b,c)) (d,(e,f))"]

private def m := Spine.standard (lem_standard% tuples .isabelle)
private theorem tuple_order : checked m ["P", "rel"] = some (true, [2,1,0], true) := by lem_rfl

run_elab do
  for name in [``hol_changed, ``isa_changed, ``local_kept, ``tuple_order, ``Origin.active, ``Site.policy,
      ``Origin.fresh, ``Origin.value, ``Origin.group, ``Site.latest_eq, ``Site.hidden, ``Site.installed, ``Original.survives,
      ``Original.realizes, ``Original.denotes, ``Original.confirmed, ``selected_iff, ``resolve_iff, ``Site.resolve_iff,
      ``origin_unavailable, ``Original.aligned, ``Original.finalInstalled, ``Site.shadowed_iff, ``Site.retains_iff, ``Original.typedDenotes, ``grouped] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on unapproved axiom {ax}"

end Silmaril.Logic.Lem.CrossTarget.Scheduled.Tests
