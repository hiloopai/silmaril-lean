module

import tests.lem.standard.Supplements
import Silmaril.Logic.Lem.Pattern.Partial.Standard
import Silmaril.Logic.Lem.Elaboration.Unavailable.Signatures.Thms
import Silmaril.Logic.Lem.Shallow.Targets
meta import Lean.Util.CollectAxioms
meta import tests.lem.standard.Supplements
meta import Silmaril.Logic.Lem.Pattern.Partial.Standard
meta import Silmaril.Logic.Lem.Elaboration.Unavailable.Signatures.Thms
meta import Silmaril.Logic.Lem.Shallow.Targets

/-! # Check PPC Storage in its original import closure

The reference signatures enter only after linking. No evaluation of the
mathematical set operations or the interpreter's foreign supplies is needed.
-/

namespace Silmaril.Logic.Lem.Tests.Storage
open Core Elaboration

private def key (name : String) : Key := ["MachineDefStorageSubsystem", name]

variable {r : Rules} {D : TypeModel} {fs : List Surface.File} (b : DevelopmentWith r D fs)

private abbrev candidate : Scheme := ⟨2, .arr (.param 0) (.arr (.param 1) .bool)⟩
private abbrev action : Scheme := ⟨2, .arr (.param 0) (.arr (.param 1) (.param 0))⟩

/-- The selected predicate permits failure of a conditional write, and
the selected action leaves the state unchanged, for all types and inputs.
This equation concerns the two exports, independently of any transition rule. -/
private def Failure : Prop :=
  ∃ (p : Shallow.Value b (key "accept_wcond_failure_cand") candidate)
    (f : Shallow.Value b (key "accept_wcond_failure_action") action)
    (hp : (b.world.bodyAt p.key).isSome) (hf : (b.world.bodyAt f.key).isSome),
    ∀ (δ : TyEnv 2) (s : (δ 0).carrier) (x : (δ 1).carrier),
      p.apply δ s x = true ∧ f.apply δ s x = s ∧
      p.readIsabelle hp δ s x = true ∧ f.readIsabelle hf δ s x = s

private def failure? : Option (PLift (Failure b)) := do
  let p ← Shallow.value? b (key "accept_wcond_failure_cand") candidate
  let f ← Shallow.value? b (key "accept_wcond_failure_action") action
  if hp : (b.world.bodyAt p.key).isSome then
    if hf : (b.world.bodyAt f.key).isSome then
      let a ← Directives.Linker.compareBodies (p.saved hp) (.lam (.lam (.bool true)))
      let h ← Directives.Linker.compareBodies (f.saved hf) (.lam (.lam (.var 1)))
      return ⟨p, f, hp, hf, by
        intro δ s x
        rw [p.readIsabelle_eq, f.readIsabelle_eq, ← p.saved_eq hp, ← f.saved_eq hf,
          a.down, h.down]
        exact ⟨rfl, rfl, rfl, rfl⟩⟩
    else none
  else none

-- Both declarations still link at their original schemes when the guard
-- is false. The body comparison must distinguish the two predicates.
#guard [true, false].all fun allowed =>
  let text := "let accept_wcond_failure_cand s wcr = " ++ toString allowed ++
    "\nlet accept_wcond_failure_action s wcr = s"
  let d := linkSourcesWith {target := .isabelle} TypeModel.unit {} [("machineDefStorageSubsystem.lem", text)]
  (d.toOption.map fun x => (failure? x.development).isSome) == some allowed

private def checkExports (root : Surface.File) (printed : String) (ordinary : Bool) : Check Unit := do
  let [file] ← parseSources [("printed.lem", printed)] | reject default "missing printed signatures"
  let ns := (fileScope b.exports b.world file "Printed").visible
  let mut exported := []
  let mut relations := 0
  for d in file.decls do
    if let .spec x _ s := d.val then
      let sig := (← signatureIn ns 256 s).val.scheme
      let k := key x.val
      unless TupleShape.clear sig.body do reject d.span s!"ambiguous printed product at {x.val}"
      if x.val == "ssmachine_trans" then
        relations := relations + 1
        if ordinary then
          if (b.world.lookup k).isSome then reject d.span "unexpected relation in a prefix"
          continue
      let some v := Shallow.value? b k sig | reject d.span s!"different or absent scheme for {x.val}"
      unless v.key == k do reject d.span s!"different canonical key for {x.val}"
      if x.val != "ssmachine_trans" then
        unless (b.world.bodyAt k).isSome do reject d.span s!"missing saved body for {x.val}"
        exported := x.val :: exported
  let names := root.decls.flatMap fun d =>
    if active r.target d.val && (d.val matches .value ..) then (inactiveBindings d.val).getD [] else []
  unless exported.reverse == names && names.length == 44 && relations == 1 do
    reject default "different declaration sites"

private def client := "open import MachineDefStorageSubsystem
val retained : bool -> list bool -> bool
let retained s r = if accept_wcond_failure_cand s r then accept_wcond_failure_action s r else false
assert set_bit : retained true [false]
assert clear_bit : retained false [true]"

private def Recovered (hooks : Hooks (some r) D) (ss : Sources) : Prop :=
  ∃ d, linkSourcesWith r D hooks ss = .ok d ∧
    ∃ fs, parseSources [("consumer.lem", client)] = .ok fs ∧
      ∃ c, linkAfter hooks d.development fs = .ok c ∧ Failure c

private def check (hooks : Hooks (some r) D) (ss : Sources) (printed : String) (ordinary : Bool) :
    Check (PLift (Recovered hooks ss)) :=
  match linked : linkSourcesWith r D hooks ss with
  | .error e => .error e
  | .ok d => do
    let b := d.development
    let some root := d.inputs.head? | reject default "no Storage root"
    unless b.order.length == 34 && b.order.getLast?.map (·.filename) == some root.filename do
      reject default "different number or order of imports"
    checkExports b root printed ordinary
    match parsed : parseSources [("consumer.lem", client)] with
    | .error e => .error e
    | .ok fs =>
      match after : linkAfter hooks b fs with
      | .error e => .error e
      | .ok c => do
        let some h := failure? c | reject default "changed conditional write failure"
        for (name, expected) in [("set_bit", true), ("clear_bit", false)] do
          unless (c.claim? ["Consumer",name]).map Claim.run == some expected do
            reject default s!"different client result for {name}"
        return ⟨d, linked, fs, parsed, c, after, h.down⟩

/-- Isolate the direct rule checker in the original declaration frame.
Do not offer it the surrounding compiler for expressions in rule arguments. -/
private def directRules (hooks : Hooks (some r) D) : Hooks (some r) D :=
  { hooks with installKeys := fun w hr hd s d pub go =>
      if d.span.start.file == "examples/ppcmem-model/machineDefStorageSubsystem.lem" &&
          (d.val matches .relations ..) then
        match Indreln.Source.Adapter.checkBatch r.target w s d pub with
        | .error e => some (.error e)
        | .ok _ => some (reject d.span "the direct checker now accepts the Storage rules")
      else hooks.installKeys w hr hd s d pub go }

private def run (t : Surface.Target) (ss : Sources) (printed : String) (ordinary control : Bool) :
    Check Unit := do
  let fs ← parseSources ss
  let paths := ss.map Prod.fst
  match Standard.prepare t fs (profile := Supplements.profile t paths) with
  | .error e => .error e
  | .ok p =>
    let add := Supplements.extras t paths
    let cfg := Supplements.setup add Supplements.guarded t p
    let base := Supplements.composable add Supplements.guarded t p
    let partials := cfg.prepared.pointOver cfg.incl base.adapter
    let i := cfg.incl.trans (Pattern.Partial.component _ _ _)
    let types := Unavailable.Signatures.adapter t ["MachineDefTypes"] cfg.prepared.types
    let hooks := (partials.combine types i.rules.1.symm).hooks
    (check (if control then directRules hooks else hooks) ss printed ordinary).map fun _ => ()

run_elab do
  for a in ← Lean.collectAxioms ``check do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
      throwError "Storage client uses unexpected axiom {a}"

end Silmaril.Logic.Lem.Tests.Storage

open Silmaril.Logic.Lem.Tests.Storage in
public def main (args : List String) : IO Unit := do
  let mode :: spec :: dir :: paths := args | throw (IO.userError "expected mode, signatures, checkout and files")
  let ordinary := mode == "ordinary"
  let control := mode == "control"
  unless ordinary || control || mode == "whole" do throw (IO.userError "unknown Storage replay mode")
  let printed ← IO.FS.readFile spec
  let ss ← paths.mapM fun (path : String) => do pure (path, ← IO.FS.readFile (System.FilePath.mk dir / path))
  let isa := Task.spawn fun _ => run .isabelle ss printed ordinary control
  match run .hol ss printed ordinary control with
  | .ok _ => throw (IO.userError "unexpected HOL4 Storage link")
  | .error e =>
    unless e.span.start.file == "examples/ppcmem-model/machineDefValue.lem" &&
        (e.span.start.line, e.span.start.column) == (116, 1) && e.message == "cannot infer mixed constrained binding" do
      throw (IO.userError (toString e))
    IO.println s!"HOL4 stopped at {e}"
  match isa.get with
  | .error e =>
    unless control && e.span.start.file == "examples/ppcmem-model/machineDefStorageSubsystem.lem" &&
        (e.span.start.line, e.span.start.column) == (526, 28) && e.message == "unsupported rule expression" do
      throw (IO.userError (toString e))
    IO.println s!"Isabelle rejected the intact rule as expected at {e}"
  | .ok _ =>
    if control then throw (IO.userError "expected the ordinary policy to reject the inductive rule")
    let scope := if ordinary then "prefix without ssmachine_trans" else "whole file including ssmachine_trans"
    IO.println s!"Isabelle linked Storage ({scope}) and 33 intact imports. All 44 named bodies and schemes checked."
    IO.println "Recovered the conditional write failure equations after a client. Its assertions evaluated to true and false."
