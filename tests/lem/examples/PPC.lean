module

public import tests.lem.standard.Supplements
public import Silmaril.Logic.Lem.CrossTarget.Order.Export
public import Silmaril.Logic.Lem.Pattern.Partial.Standard
public import Silmaril.Logic.Lem.Elaboration.Unavailable.Signatures.Thms

/-! # Shared opt-in policies for original PPC source imports -/

@[expose] public section
namespace Silmaril.Logic.Lem.Tests.PPC
open Elaboration
variable {t : Surface.Target} (paths : List String) (p : Lem.Standard.Prepared t)

def setup := Supplements.setup (Supplements.extras t paths) Supplements.guarded t p

def patterns :=
  let cfg := setup paths p
  let base := Supplements.composable (Supplements.extras t paths) Supplements.guarded t p
  cfg.prepared.pointOver cfg.incl base.adapter

def component := (setup paths p).incl.trans (Pattern.Partial.component (setup paths p).prepared.patterns _ _)

def types := Unavailable.Signatures.adapter t ["MachineDefTypes"] (setup paths p).prepared.types

/-- Indices map the installed slots to the external quantifier and
dictionary lists. Requirements retain the external class identities. -/
structure Compared where
  name : String
  params : List Nat
  slots : List Nat
  needs : List (Key × Nat)

def Compared.exact (c : Compared) : Bool :=
  c.params == List.range c.params.length && c.slots == List.range c.slots.length

/-- Check each printed type, tuple grouping and constraint *after* linking.
Preserve the producer's order, including the predicate printed first in
Thread. Check the order of both source subsequences independently. -/
def checkExports {r D fs} (b : DevelopmentWith r D fs) (root : Surface.File)
    (printed : String) (absent : List String := []) (info : Classes.Adapter.Inventory := {}) :
    Check (List Compared) := do
  let some owner := moduleName root | reject default "missing root module"
  let [file] ← parseSources [("printed.lem", printed)] | reject default "missing printed signatures"
  let ns := (fileScope b.exports b.world file "Printed").visible
  let values := root.decls.flatMap fun d =>
    if active r.target d.val && (d.val matches .value ..) then (inactiveBindings d.val).getD [] else []
  let relations := root.decls.flatMap fun d =>
    if active r.target d.val && (d.val matches .relations ..) then (inactiveBindings d.val).getD [] else []
  let some m := b.exports.lookup owner | reject default "missing public module"
  unless m.exports.values.reverse == (values ++ relations).map (fun x => (x, [owner, x])) do
    reject default s!"different public declaration order in {owner}"
  let mut rows := #[]
  let mut skipped := []
  for d in file.decls do
    if d.val matches .modules .. then continue
    let .spec x none s := d.val | reject d.span "expected a printed specification"
    let sig ← Classes.Source.signatureIn ns (info.constraints ns) 256 s
    let q := sig.qualified
    let k := [owner, x.val]
    if absent.contains x.val then
      if (b.world.lookup k).isSome then reject d.span "unexpected relation in a prefix"
      skipped := x.val :: skipped
      continue
    let some key := sig.shape | reject d.span s!"unresolved printed grouping at {x.val}"
    let some v := CrossTarget.Order.export? b.world info.context (publicNames b.exports) k q key.val
      | reject d.span s!"different or absent scheme for {x.val}"
    if values.contains x.val && !(b.world.bodyAt k).any (·.scheme == v.q.lower) then
      reject d.span s!"missing saved body for {x.val}"
    let params := List.ofFn fun i => (v.alignment.params i).val
    let slots := List.ofFn fun i => (v.alignment.slots i).val
    rows := rows.push (Compared.mk x.val params slots (q.needs.map fun u => (u.cls.path, u.param.val)))
  let names := rows.toList.map (·.name)
  unless names.filter values.contains == values && names.filter relations.contains == relations &&
      names.length == values.length + relations.length && skipped.reverse == absent do
    reject default "different declaration sites"
  return rows.toList

end Silmaril.Logic.Lem.Tests.PPC
