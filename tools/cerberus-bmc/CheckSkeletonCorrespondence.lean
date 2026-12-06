module

import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.CatSource.Defs
import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.Check.Thms
import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.WritePayload.Defs
import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.ExactRf.Defs
import Silmaril.Compiler.Core.Verified.GlobalBranch.Comparison.Thms
import Silmaril.Cerberus.Codec.WellFormed.Defs
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.WritePayload.Defs
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.ExactRf.Defs
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.CatSource.Defs
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.Check.Thms
meta import Silmaril.Compiler.Core.Verified.GlobalBranch.Comparison.Thms
meta import Silmaril.Cerberus.Codec.WellFormed.Defs

open Silmaril.Cerberus Bmc.GlobalScalarInit

public def main (args : List String) : IO Unit := do
  let typed :: skeleton :: provenance :: gz :: extras := args |
    throw (IO.userError "usage: CheckSkeletonCorrespondence TYPED SKELETON PROVENANCE RUNTIME_CORE_SEXP_GZ [GUARD [DEPENDENCIES [MEMORY [BOUNDS [SAME_LOC [POINTER_SUPPORT [WRITE_PAYLOAD [EXACT_RF [CAT_SOURCE [ENUMERATOR [PROJECTED [RETURN [ADMISSION]]]]]]]]]]]]]")
  unless extras.length ≤ 13 do throw (IO.userError "too many capture files")
  let some c := TypedBranch.decode (← IO.FS.readFile typed) | throw (IO.userError "typed selection")
  let u ← match Branch.SkeletonV1.decode (← IO.FS.readFile skeleton) with
    | .ok u => pure u
    | .error msg => throw (IO.userError msg)
  let some sites := TypedBranch.Skeleton.decode (← IO.FS.readFile provenance) |
    throw (IO.userError "generation provenance")
  let out ← IO.Process.output {cmd := "gzip", args := #["-dc", gz]}
  let .ok doc := Codec.WellFormed.parseDocument out.stdout | throw (IO.userError "runtime document")
  unless out.exitCode == 0 && doc.commit == TypedProfile.commit do throw (IO.userError "runtime pin")
  -- As in the operational replay, use checked local initialization to supply
  -- slot observations. This is not an identification with upstream addresses.
  let seed : Mem.Concrete.State := {nextId := 6, lastAddress := 109}
  let some prepared := TypedBranch.Initialized.prepare c doc.file seed ∅ 256 20 21 22 |
    throw (IO.userError "initialized branch preparation")
  let some k := TypedBranch.Skeleton.check c
      (TypedBranch.Initialized.SlotRun.observations prepared.slot prepared.createId prepared.storeId)
      prepared.first u sites |
    throw (IO.userError "skeleton does not correspond to selected typed source")
  IO.println s!"checked source ID bijection {TypedBranch.Skeleton.idMap k.bindings}; raw po/ctrl and projected po/asw/ctrl agree"
  if let path :: remaining := extras then
    let some g := TypedBranch.GuardBinding.decode (← IO.FS.readFile path) |
      throw (IO.userError "guard binding capture syntax")
    let some q := TypedBranch.GuardBinding.link k g |
      throw (IO.userError "guard capture does not link to typed branch and read")
    unless decide (TypedBranch.GuardBinding.Semantics.Decision.Matches g k.shape.body.compare q.guardLoad) do
      throw (IO.userError "queued decision does not match the signed guard profile")
    unless decide (TypedBranch.GuardBinding.Semantics.Activity.Matches k g) do
      throw (IO.userError "row guard trees do not match the six-row activity profile")
    IO.println s!"checked guard at {g.branchPath}: BindLet slot {g.decision.slot}, guard load {q.guardLoadId}, {g.support.length} support clauses; all six raw guard trees matched"
    if let dependencies :: rest := remaining then
      let some d := TypedBranch.Skeleton.Dependencies.decode (← IO.FS.readFile dependencies) |
        throw (IO.userError "dependency capture syntax")
      let some joint := TypedBranch.Skeleton.Dependencies.checkStaticActivity k d g |
        throw (IO.userError "raw/projected dependencies do not match the static/activity profile")
      IO.println s!"checked dependency projection and typed renaming: raw addr={d.raw.addr}, data={d.raw.data}, ctrl={d.raw.ctrl}; projected addr={d.projected.addr}, data={d.projected.data}, ctrl={d.projected.ctrl}"
      if let path :: setup := rest then
        let some m := TypedBranch.Skeleton.MemoryAssertions.decode (← IO.FS.readFile path) |
          throw (IO.userError "memory assertion capture syntax")
        unless TypedBranch.Skeleton.MemoryAssertions.check joint m do
          throw (IO.userError "memory assertion attachment to the static carrier or queue")
        let selected := (m.groups.map (fun (_, terms) => terms.length)).sum
        IO.println s!"checked structural memory attachment: {m.rows.length} events, {selected} selected terms of {m.queueCount} queued (not evaluated)"
        if let path :: loc := setup then
          let some b := TypedBranch.Skeleton.TargetBounds.decode (← IO.FS.readFile path) |
            throw (IO.userError "target setup capture syntax")
          let some target := TypedBranch.Skeleton.TargetBounds.link joint m b |
            throw (IO.userError "signed-int setup does not match the RF / decision declarations or checked shape")
          IO.println s!"checked signed-int setup at installed slots {b.min.installedSlot}, {b.max.installedSlot} (not evaluated)"
          if let path :: pointer := loc then
            let some c := TypedBranch.Skeleton.SameLocation.decode (← IO.FS.readFile path) |
              throw (IO.userError "same_loc capture syntax")
            let some loc := TypedBranch.Skeleton.SameLocation.link target c |
              throw (IO.userError "ordered same_loc equations or queue attachment")
            IO.println s!"checked {c.entries.length} ordered same_loc equations (not evaluated)"
            if let path :: payload := pointer then
              let some p := TypedBranch.Skeleton.PointerSupport.decode (← IO.FS.readFile path) |
                throw (IO.userError "pointer support capture syntax")
              let some _ := TypedBranch.Skeleton.PointerSupport.link joint.link loc p |
                throw (IO.userError "pointer producer, scope, or span attachment")
              IO.println s!"checked {p.producers.length} pointer BindLet producers and event spans (not evaluated)"
              if let path :: rf := payload then
                let some attributed := TypedBranch.Skeleton.PointerSupport.Semantics.attach joint loc p |
                  throw (IO.userError "pointer slot attribution")
                let some w := TypedBranch.Skeleton.WritePayload.decode (← IO.FS.readFile path) |
                  throw (IO.userError "write payload capture syntax")
                let some writeLink := TypedBranch.Skeleton.WritePayload.link attributed w |
                  throw (IO.userError "write operand, BindLet scope, or wval attachment")
                IO.println s!"checked {w.producers.length} payload BindLets and four Common wval equations (not evaluated)"
                if let path :: cat := rf then
                  let some exactRf := TypedBranch.Skeleton.ExactRf.decode (← IO.FS.readFile path) |
                    throw (IO.userError "exact RF capture syntax")
                  let some lr := TypedBranch.Skeleton.ExactRf.link joint m exactRf |
                    throw (IO.userError "Event inventory or exact Common RF trees")
                  IO.println s!"checked {exactRf.constructors.length} actual Event constructors and both full RF clauses (not evaluated)"
                  if let path :: receipt := cat then
                    let some co := TypedBranch.Skeleton.CatSource.decode (← IO.FS.readFile path) |
                      throw (IO.userError "CAT source capture syntax")
                    let some catLink := TypedBranch.Skeleton.CatSource.link lr co |
                      throw (IO.userError "CAT sources, installed queue attachment, or RF prefix identity")
                    IO.println s!"checked {co.entries.length} CAT source roots and mapping references (not evaluated)"
                    if let path :: projected := receipt then
                      let some e := TypedBranch.Skeleton.Enumerator.decode (← IO.FS.readFile path) |
                        throw (IO.userError "enumerator capture syntax")
                      unless TypedBranch.Skeleton.Enumerator.check e && TypedBranch.Skeleton.Enumerator.agreesCat e co do
                        throw (IO.userError "enumerator queue, return, or block-history receipt")
                      IO.println s!"checked {e.iterations.length} enumerator receipt(s), {e.slots.length} original slots, {e.tracked.length} tracked payloads (observer revalidation; no model replay in Lean)"
                      if let path :: returnFiles := projected then
                        let some projection := TypedBranch.Skeleton.Projected.decode (← IO.FS.readFile path) |
                          throw (IO.userError "projected execution capture syntax")
                        unless TypedBranch.Skeleton.Projected.check projection e co d u do
                          throw (IO.userError "projected actions, relations, blocker, or receipt attachment")
                        IO.println "checked active/projected execution and positive-edge blocker readouts; observed primitive and return values agree"
                        if let path :: admissionFiles := returnFiles then
                          let some r := TypedBranch.Skeleton.ReturnJoin.decode (← IO.FS.readFile path) |
                            throw (IO.userError "return slice syntax")
                          unless r.functionKey == projection.functionKey && r.slices.length == projection.executions.length &&
                              (r.slices.zip (e.iterations.zip projection.executions)).all (fun (s,it,g) =>
                                TypedBranch.Skeleton.ReturnJoin.exact s &&
                                (TypedBranch.Skeleton.ReturnJoin.core s).isSome &&
                                TypedBranch.Skeleton.ReturnJoin.agrees s e it g) do
                            throw (IO.userError "return expression, installed converter or receipt attachment")
                          IO.println "checked original return expression and installed converter/row-5 slice (structural join)"
                          if let [path] := admissionFiles then
                            let some a := TypedBranch.Skeleton.Admission.decode (← IO.FS.readFile path) |
                              throw (IO.userError "admission syntax")
                            unless a.functionKey == projection.functionKey && a.slices.length == e.iterations.length do
                              throw (IO.userError "admission function/iteration inventory")
                            let some rf' := TypedBranch.Skeleton.ExactRf.Semantics.attach lr |
                              throw (IO.userError "admission RF attribution")
                            let some wr := TypedBranch.Skeleton.WritePayload.Semantics.attach writeLink |
                              throw (IO.userError "admission write attribution")
                            if hp : prepared.pin then
                              if hr : prepared.roles k.bindings then
                                for (s,it,ret,graph) in a.slices.zip (e.iterations.zip (r.slices.zip projection.executions)) do
                                  let inputs : TypedBranch.Skeleton.Admission.Inputs := ⟨g,b,p,c,w,exactRf,co,ret,graph⟩
                                  let some core := TypedBranch.Skeleton.ReturnJoin.core ret | throw (IO.userError "return core")
                                  match ok : TypedBranch.Skeleton.Admission.check s e it inputs with
                                  | none => throw (IO.userError "shared valuation did not satisfy the attached slices or readouts")
                                  | some table =>
                                    if he : prepared.graphCheck k co d graph then
                                      have _compared := prepared.compare ∅ k hp hr s e it inputs table ok he
                                        catLink rf' attributed wr target core
                                      IO.println s!"one admitted valuation ({table.length} keys): checked typed roles and projected edges; initialized Raw Load; Store; Load and original return agree at 23"
                                    else throw (IO.userError "selected graph does not match the linked typed roles")
                              else throw (IO.userError "source row does not match its initializer/reader role")
                            else throw (IO.userError "unexpected pinned source literals")
