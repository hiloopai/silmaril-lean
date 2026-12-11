module

public import tests.lem.standard.Supplements
public import Silmaril.Logic.Lem.Shallow.Defs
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

/-- Compare the entire unqualified printed interface *after* linking.
The Storage prefix also checks absence of the one omitted predicate. -/
def checkExports {r D fs} (b : DevelopmentWith r D fs) (root : Surface.File)
    (printed : String) (absent : List String := []) : Check (List String) := do
  let some owner := moduleName root | reject default "missing root module"
  let [file] ← parseSources [("printed.lem", printed)] | reject default "missing printed signatures"
  let ns := (fileScope b.exports b.world file "Printed").visible
  let values := root.decls.flatMap fun d =>
    if active r.target d.val && (d.val matches .value ..) then (inactiveBindings d.val).getD [] else []
  let relations := root.decls.flatMap fun d =>
    if active r.target d.val && (d.val matches .relations ..) then (inactiveBindings d.val).getD [] else []
  let mut names := []
  for d in file.decls do
    if let .spec x _ s := d.val then
      let sig := (← signatureIn ns 256 s).val.scheme
      let k := [owner, x.val]
      unless TupleShape.clear sig.body do reject d.span s!"ambiguous printed product at {x.val}"
      names := x.val :: names
      if absent.contains x.val then
        if (b.world.lookup k).isSome then reject d.span "unexpected relation in a prefix"
        continue
      let some v := Shallow.value? b k sig | reject d.span s!"different or absent scheme for {x.val}"
      unless v.key == k do reject d.span s!"different canonical key for {x.val}"
      if values.contains x.val && (b.world.bodyAt k).isNone then
        reject d.span s!"missing saved body for {x.val}"
  unless names.reverse == values ++ relations ++ absent do reject default "different declaration sites"
  return values ++ relations

end Silmaril.Logic.Lem.Tests.PPC
