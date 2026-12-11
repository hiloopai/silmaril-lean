module

import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Qualified.Residual.File
import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Qualified.Residual.Probe.Thms
import all Init.Data.String.Defs
import all Silmaril.Logic.Lem.Shallow.Notation
meta import Lean.Util.CollectAxioms

/-! # Original recursive declarations and clients of their public schemes -/

namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Qualified.Residual
open Core
open scoped Shallow

namespace Example

private def unsignedUse := lem_files% ["client.lem" =>
"open import Casefile
instance (C bool) let see x = x end
assert yes : second false true
assert no : first false true
"]

private def signedUse := lem_files% ["client.lem" =>
"open import Casefile
instance (C bool) let see x = x end
instance (D bool) let other x = false end
instance (E bool) let extra x = false end
assert yes : second false true
assert no : first false true
"]

private def imported (isa extras : Bool) :=
  Elaboration.linkAfter (Classes.Adapter.hooks (cls isa) 64) (development isa extras)
    (if extras then signedUse.val else unsignedUse.val)

private def linked (isa extras : Bool) := Shallow.success (imported isa extras)
  (by cases isa <;> cases extras <;> lem_rfl)

private theorem claims (isa extras : Bool) :
    (linked isa extras).val.claims.map Elaboration.Claim.run = [true, false] := by
  cases isa <;> cases extras <;> lem_rfl

-- Outside the recursive scope the second argument of each *public*
-- scheme remains mandatory, even though its value has no effect.
private theorem needs_extra (isa : Bool) :
    (Elaboration.linkAfter (Classes.Adapter.hooks (cls isa) 64) (development isa true) unsignedUse.val).toOption.isNone := by
  cases isa <;> lem_rfl

private def noLive := lem_files% ["casefile.lem" =>
"class (D 'a) val other : 'a -> bool end
class (E 'a) val extra : 'a -> bool end
val first : forall 'a. D 'a => bool -> 'a -> bool
val second : forall 'a. E 'a => bool -> 'a -> bool
let rec first stop x = if stop then true else second true x
and second stop x = if stop then false else first true x
"]

private def called := lem_files% ["casefile.lem" =>
"class (C 'a) val see : 'a -> bool end
class (D 'a) val other : 'a -> bool end
val helper : forall 'a. C 'a, D 'a => 'a -> bool
let helper x = see x
let rec first stop x = if stop then helper x else second true x
and second stop x = if stop then false else first true x
"]

private def singleton := lem_files% ["casefile.lem" =>
"class (C 'a) val see : 'a -> bool end
let rec first stop x = if stop then see x else first true x
"]

private def inspect (isa : Bool) (f : Surface.File) : Option (Needs 1 × List (Needs 1)) := do
  let some z := (layout? isa f).toOption | none
  let js := z.val.2
  let some (.install s d _) := js.getLast? | none
  let some ⟨v, c⟩ := (Elaboration.compileWith 64 (start isa) (Classes.Adapter.hooks (cls isa) 64) js.dropLast).toOption
    | none
  let info := Classes.Adapter.inventory ((cls isa).readNotes c.extension.rules_eq) s.visible
  let .value (.recursive .all bs) := d.val | none
  let ns := bs.map Source.name
  let localSig : Signature 1 ns.length := ⟨fun _ => .bool, fun _ => .arr (.param 0) .bool⟩
  let some rows := rows? v s info ps ns localSig (fun i => bs.get (i.cast (List.length_map Source.name))) 64 | none
  let some ⟨pub, _⟩ := rows.val.infer? 64 | none
  return (union rows.val.uses, List.ofFn fun i => (pub i).needs)

private theorem external (isa : Bool) : inspect isa called.val[0] = some ([C, D], [[C, D], [C, D]]) := by
  cases isa <;> lem_rfl

example (isa : Bool) : inspect isa singleton.val[0] = some ([C], [[C]]) := by cases isa <;> lem_rfl
example (isa : Bool) : inspect isa noLive.val[0] = some ([], [[D], [E]]) := by cases isa <;> lem_rfl
example (isa : Bool) : inspect isa (file true) = some ([C], [[C,D], [C,E]]) := by cases isa <;> lem_rfl
example (isa : Bool) : inspect isa (file false) = some ([C], [[C], [C]]) := by cases isa <;> lem_rfl

end Example

namespace Probe

private def client := lem_files% ["use.lem" =>
"open import Probe
instance (Test bool) let probe x = x end
instance forall 'a. (Test (list 'a)) let probe xs = false end
assert across : wide false true [false]
assert swap : wide true [true] false
assert no : narrow false false
assert yes : narrow true true
"]

private def linked (isa : Bool) := Shallow.success
  (Elaboration.linkAfter (Classes.Adapter.hooks (Example.cls isa) 64) (development isa) client.val)
  (by cases isa <;> lem_rfl)

private theorem claims (isa : Bool) :
    (linked isa).val.claims.map Elaboration.Claim.run = [true, false, false, true] := by
  cases isa <;> lem_rfl

private abbrev bools : TyEnv 2 := fun _ => ⟨Bool, false⟩

example (isa : Bool) : (named isa 0).apply bools (fun _ => false, true) (fun _ => true, false) false false true = true := by
  cases isa <;> lem_rfl

example (isa : Bool) : (group? isa true).isNone := by cases isa <;> lem_rfl

private theorem inferred_order (isa : Bool) :
    ((rows isa false).val.infer? 64).map (fun e => (e.2.1.spec 0, e.2.1.spec 1)) =
      some (schemes.spec 0, schemes.spec 1) := by cases isa <;> lem_rfl

example (isa : Bool) : ((rows isa true).val.infer? 64).isNone := by cases isa <;> lem_rfl

end Probe

run_elab do
  for name in [``Rows.admissible_iff, ``Rows.minimal, ``Rows.inference_iff, ``Rows.written_typed, ``Origin.absent, ``Origin.lexical_iff,
      ``Origin.calls, ``Origin.independent, ``Origin.exists_iff, ``Origin.unique_expansion, ``Origin.realized_iff,
      ``Origin.installed, ``Origin.installed_generic, ``Origin.installed_source, ``Origin.exposes,
      ``Example.original, ``Example.realized, ``Example.direct, ``Example.claims, ``Example.needs_extra, ``Example.external,
      ``Probe.no_elaboration, ``Probe.public_equations, ``Probe.inferred_order,
      ``Probe.collected, ``Probe.missing, ``Probe.no_origin, ``Probe.at_export, ``Probe.realized, ``Probe.original, ``Probe.claims] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on unapproved axiom {ax}"

end Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Qualified.Residual
