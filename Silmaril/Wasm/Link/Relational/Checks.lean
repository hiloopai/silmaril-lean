module

import Silmaril.Wasm.Link.Relational.Thms
import Silmaril.Wasm.Det.Link.Litmus.Defs
import Silmaril.Wasm.Verify.Kernel.Defs
import Silmaril.Wasm.Wac.ElabExample.Thms

namespace Silmaril.Wasm.Link.Relational.Checks

open Silmaril.Wasm.Det.Link.Litmus
open Silmaril.Wasm.Wac.ElabExample

private theorem core_fixture : ((linkP, linkC), linkL) ∈ Core.link "p" :=
  Core.checkedMerge_pair_sound (consumerNamespace := "consumer") (by kernel_rfl)

private def coreType (m : Module) : Validation.CModuleType :=
  (Validation.validate? m).getD ⟨[], []⟩

private theorem core_remaps : ∃ w : GC.Recipe.Assembly "p" linkP linkC linkL,
    ∃ fp, Core.footprint w = some fp ∧ fp.relocation.types = 1 ∧
      fp.relocation.imports = [⟨0⟩] ∧ fp.result.imports = [] ∧
      fp.result.exports.map (fun e => (e.1.name, e.1.index)) =
        [("seven", .func ⟨0⟩), ("eight", .func ⟨1⟩)] := by
  obtain ⟨w, _⟩ := Core.link_footprint core_fixture
  have providerType : w.providerType = coreType linkP := by simp [coreType, w.providerValidation]
  have consumerType : w.consumerType = coreType linkC := by simp [coreType, w.consumerValidation]
  have resolvedByLinker : GC.resolveImports? "p" linkP linkC (coreType linkP) (coreType linkC) =
      some [⟨0⟩] := by kernel_rfl
  have resolved : w.imports = [⟨0⟩] := by
    have imports := w.resolved
    rw [providerType, consumerType, resolvedByLinker] at imports
    exact Option.some.inj imports.symm
  let fp : Core.Footprint := ⟨"p", Core.interface linkP w.providerType,
    Core.interface linkC w.consumerType, Core.interface linkL (coreType linkL),
    GC.Recipe.relocation linkP w.imports⟩
  have resultType : Validation.validate? linkL = some (coreType linkL) := by kernel_rfl
  refine ⟨w, fp, ?_, rfl, resolved, ?_, ?_⟩
  · simp [Core.footprint, resultType, fp]
  · change (Core.interface linkL (coreType linkL)).imports = []
    kernel_rfl
  · change (Core.interface linkL (coreType linkL)).exports.map (fun e => (e.1.name, e.1.index)) = _
    kernel_rfl

private theorem core_rejects (result : Module) : ((linkP, linkC), result) ∉ Core.link "other" := by
  intro h
  have noLink : GC.link? "other" linkP linkC = none := by kernel_rfl
  have linked := Core.link_iff.mp h
  rw [noLink] at linked
  cases linked

private def componentGraph : Wac.CGraph := (Wac.elabDoc inferEnv inferDoc).toOption.getD {}

private theorem component_fixture : ((inferEnv, inferDoc), componentGraph) ∈ Component.link := by
  apply Component.link_iff.mpr
  have ok : (Wac.elabDoc inferEnv inferDoc).isOk = true := by decide +kernel
  cases run : Wac.elabDoc inferEnv inferDoc with
  | error _ =>
    rw [run] at ok
    cases (show false = true from ok)
  | ok _ => simp [componentGraph, run, Except.toOption]

private theorem component_wires :
    ((Component.footprint componentGraph).imports.lookup "foo:bar/baz" = some (0, bazI)) ∧
    ((Component.footprint componentGraph).exports = [("run", 6, some fUnit)]) ∧
    ((Component.footprint componentGraph).wiring.any fun (node, i) =>
      i == 3 && node.op == .alias 2 "wasi:io/input-stream" && node.kind == inI) = true ∧
    ((Component.footprint componentGraph).wiring.any fun (node, i) =>
      match node.op with
      | .inst "a:b" _ args => i == 5 && args.lookup "wasi:io/input-stream" == some 3
      | _ => false) = true := by
  decide +kernel

private theorem component_rejects (result : Wac.CGraph) :
    ((inferEnv, mismatchDoc), result) ∉ Component.link := by
  intro h
  have rejected := mismatch
  rw [Component.link_iff.mp h] at rejected
  contradiction

#print axioms core_remaps
#print axioms core_rejects
#print axioms component_fixture
#print axioms component_wires
#print axioms component_rejects

end Silmaril.Wasm.Link.Relational.Checks
