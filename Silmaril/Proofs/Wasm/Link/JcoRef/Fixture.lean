module

public import Silmaril.Wasm.Link.JcoRef.Fixture.Defs
public import Silmaril.Wasm.Link.Relational.Thms
public import Silmaril.Semantics.ModuleTranslation.Link.Defs
public import Silmaril.Wasm.JcoTool.RefSimpleI.Thms
import Silmaril.Wasm.JcoTool.XParse.Thms
import Silmaril.Wasm.Component.BinaryAsync.Thms
import Silmaril.Wasm.Verify.Kernel.Defs

/-! # Read-back and link proofs for the scalar jco fixture -/

@[expose] public section

namespace Silmaril.Proofs.Wasm.Link.JcoRef.Fixture

open Silmaril.Wasm
open Silmaril.Wasm.Link
open Silmaril.Wasm.Link.JcoRef
open Silmaril.Wasm.Link.JcoRef.Fixture
open Silmaril.Wasm.JcoTool
open Silmaril.Semantics.ModuleTranslation.Link (Forth guardInputs)

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private def dblAst : XAst :=
  (RefSimple.emitRef dblCore imported).toOption.getD ⟨[]⟩

private def quadAst : XAst :=
  (RefSimpleI.emitRefI quadCore imported exported).toOption.getD ⟨[]⟩

private def mismatchAst : XAst :=
  (RefSimple.emitRef dblCore retyped).toOption.getD ⟨[]⟩

private def plain (x : XAst) : Component.Binary.Ast :=
  x.toAst.getD ⟨[]⟩

/- Use the encoder round trips to check the pinned bytes through the readers.
This keeps parsing with a byte-sized grammar depth out of kernel reduction. -/
private theorem dbl_read : RefSimple.readSimple providerBytes = .ok providerSimple := by
  have he : dblAst.encode = some providerBytes := by kernel_rfl
  unfold RefSimple.readSimple ToolV.refCore3
  rw [xparse_encode he]; (change _ = _; kernel_rfl)

private theorem quad_read : RefSimpleI.readSimpleI socketBytes = .ok socketSimple := by
  have he : quadAst.encode = some socketBytes := by kernel_rfl
  have conv : LayoutRef.toRef Binary.Core.decode? quadAst.norm = some socketSimple.toRef := by
    kernel_rfl
  have shape : RefSimpleI.ofRefI? socketSimple.toRef = some socketSimple := by kernel_rfl
  have checked : RefSimpleI.checkI socketSimple = true := by
    unfold RefSimpleI.checkI RefSimpleI.importTypesOk
    rw [Perf.ValidateR.validateR_eq]
    kernel_rfl
  simp [RefSimpleI.readSimpleI, ToolV.refCore3, xparse_encode he,
    Perf.CoreDecode.decodeF_eq, conv, shape, checked, bind, Except.bind, pure, Except.pure]

private theorem mismatch_read : RefSimple.readSimple mismatchedBytes = .ok mismatchSimple := by
  have he : mismatchAst.encode = some mismatchedBytes := by kernel_rfl
  unfold RefSimple.readSimple ToolV.refCore3
  rw [xparse_encode he]; (change _ = _; kernel_rfl)

private theorem dbl_pkg : Wac.TypeOf.decodeAnyX providerBytes = .ok (providerPackage, []) := by
  have he : Component.Binary.encode (plain dblAst) = some providerBytes := by kernel_rfl
  unfold Wac.TypeOf.decodeAnyX Wac.Bridge.decodePkg
  rw [Component.Binary.parse_encode he, Component.BinaryAsync.parseX_encode he]; (change _ = _; kernel_rfl)

private theorem quad_pkg : Wac.TypeOf.decodeAnyX socketBytes = .ok (socketPackage, []) := by
  have he : Component.Binary.encode (plain quadAst) = some socketBytes := by kernel_rfl
  unfold Wac.TypeOf.decodeAnyX Wac.Bridge.decodePkg
  rw [Component.Binary.parse_encode he, Component.BinaryAsync.parseX_encode he]; (change _ = _; kernel_rfl)

private theorem mismatch_pkg : Wac.TypeOf.decodeAnyX mismatchedBytes = .ok (mismatchPackage, []) := by
  have he : Component.Binary.encode (plain mismatchAst) = some mismatchedBytes := by kernel_rfl
  unfold Wac.TypeOf.decodeAnyX Wac.Bridge.decodePkg
  rw [Component.Binary.parse_encode he, Component.BinaryAsync.parseX_encode he]; (change _ = _; kernel_rfl)

attribute [local irreducible] RefSimple.readSimple RefSimpleI.readSimpleI Wac.TypeOf.decodeAnyX

private theorem projects_unique {S : Type} {read : ByteArray → Except String S}
    {project : Wac.PkgType → S → Projection} {bytes : ByteArray} {p₁ p₂ : Projection}
    (h₁ : (bytes, p₁) ∈ projects read project) (h₂ : (bytes, p₂) ∈ projects read project) :
    p₁ = p₂ := by
  obtain ⟨s₁, pkg₁, _, hs₁, hp₁, rfl⟩ := h₁
  obtain ⟨s₂, pkg₂, _, hs₂, hp₂, rfl⟩ := h₂
  have hs : s₁ = s₂ := Except.ok.inj (hs₁.symm.trans hs₂)
  have hp : pkg₁ = pkg₂ := congrArg Prod.fst (Except.ok.inj (hp₁.symm.trans hp₂))
  rw [hs, hp]

theorem translations :
    (providerBytes, provider) ∈ providerTranslation ∧ (socketBytes, socket) ∈ socketTranslation :=
  ⟨⟨providerSimple, providerPackage, [], dbl_read, dbl_pkg, rfl⟩,
    ⟨socketSimple, socketPackage, [], quad_read, quad_pkg, rfl⟩⟩

theorem readback :
    RefSimple.readSimple providerBytes = .ok providerSimple ∧
      RefSimpleI.readSimpleI socketBytes = .ok socketSimple :=
  ⟨dbl_read, quad_read⟩

theorem core_decode :
    Binary.Core.decode? dblCore = some provider.mod ∧ Binary.Core.decode? quadCore = some socket.mod := by
  exact ⟨by kernel_rfl, by kernel_rfl⟩

theorem flat_abi :
    socket.imports.map (fun (name, t) => (name, t.flat)) =
      [("double", ⟨[.int .i32], [.int .i32]⟩), ("is-odd", ⟨[.int .i32], [.int .i32]⟩)] ∧
      socket.exports.map (fun e => (e.name, e.ty.flat)) =
      [("quad", ⟨[.int .i32], [.int .i32]⟩), ("odd-double", ⟨[.int .i32], [.int .i32]⟩)] := by
  exact ⟨by kernel_rfl, by kernel_rfl⟩

theorem interface_maps :
    provider.imports = [] ∧
      provider.exports.map (fun e => (e.name, e.ty, e.core)) =
        [("double", ⟨[.u32], [.u32]⟩, 0), ("is-odd", ⟨[.u32], [.bool]⟩, 1)] ∧
      socket.imports = imported ∧
      socket.exports.map (fun e => (e.name, e.ty, e.core)) =
        [("quad", ⟨[.u32], [.u32]⟩, 0), ("odd-double", ⟨[.u32], [.bool]⟩, 1)] ∧
      packages.map Prod.fst = ["plug:socket", "plug:p0"] ∧
      provider.package.imports = [] ∧ provider.package.exports = [("double", dblKind), ("is-odd", oddKind)] ∧
      socket.package.imports = provider.package.exports ∧
      socket.package.exports = [("quad", dblKind), ("odd-double", oddKind)] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> kernel_rfl

private theorem graph_receipt : Wac.elabDoc packages document = .ok graph := by
  kernel_rfl

theorem component_link : ((providerBytes, socketBytes), graph) ∈ componentPlug document :=
  ⟨providerPackage, socketPackage, [], [], dbl_pkg, quad_pkg,
    (Relational.Component.link_iff (packages := packages) (document := document) (result := graph)).mpr graph_receipt⟩

theorem wac_maps :
    (Relational.Component.footprint graph).imports = [] ∧
      graph.opOf? 0 = some (.inst "plug:p0" [] []) ∧
      graph.opOf? 1 = some (.alias 0 "double") ∧
      graph.opOf? 2 = some (.alias 0 "is-odd") ∧
      graph.opOf? 3 = some (.inst "plug:socket" socket.package.imports [("double", 1), ("is-odd", 2)]) ∧
      (Relational.Component.footprint graph).exports =
        [("quad", 4, some dblKind), ("odd-double", 5, some oddKind)] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> kernel_rfl

theorem core_link : ((provider, socket), merged) ∈ coreLink "env" :=
  Relational.Core.checkedMerge_pair_sound (ns := "env") (consumerNamespace := "quad")
    (provider := provider.mod) (consumer := socket.mod) (result := merged) (by kernel_rfl)

private def typeOf (m : Module) : Validation.CModuleType :=
  (Validation.validate? m).getD ⟨[], []⟩

private def footprint : Relational.Core.Footprint :=
  ⟨"env", Relational.Core.interface provider.mod (typeOf provider.mod),
    Relational.Core.interface socket.mod (typeOf socket.mod),
    Relational.Core.interface merged (typeOf merged), GC.Recipe.relocation provider.mod [⟨0⟩, ⟨1⟩]⟩

private theorem core_footprint :
    ∃ w : GC.Recipe.Assembly "env" provider.mod socket.mod merged,
      Relational.Core.footprint w = some footprint := by
  obtain ⟨w, _⟩ := Relational.Core.link_footprint core_link
  have hp : w.providerType = typeOf provider.mod := by simp [typeOf, w.providerValidation]
  have hs : w.consumerType = typeOf socket.mod := by simp [typeOf, w.consumerValidation]
  have hr : GC.resolveImports? "env" provider.mod socket.mod (typeOf provider.mod)
      (typeOf socket.mod) = some [⟨0⟩, ⟨1⟩] := by kernel_rfl
  have hi := w.resolved
  rw [hp, hs, hr, Option.some.injEq] at hi
  have hv : Validation.validate? merged = some (typeOf merged) := by kernel_rfl
  exact ⟨w, by simp [Relational.Core.footprint, hv, footprint, hp, hs, ← hi]⟩

theorem core_maps :
    ∃ w : GC.Recipe.Assembly "env" provider.mod socket.mod merged,
      ∃ fp, Relational.Core.footprint w = some fp ∧
        GC.resolveImportsExact? "env" provider.mod socket.mod w.providerType w.consumerType =
          some fp.relocation.imports ∧
        fp.consumer.imports.map (fun (i, _) => (i.moduleName, i.name)) =
          [("env", "double"), ("env", "is-odd")] ∧
        fp.relocation.imports = [⟨0⟩, ⟨1⟩] ∧
        fp.result.exports.map (fun (e, _) => (e.name, e.index)) =
          [("double", .func ⟨0⟩), ("is-odd", .func ⟨1⟩), ("quad", .func ⟨2⟩), ("odd-double", .func ⟨3⟩)] := by
  obtain ⟨w, hw⟩ := core_footprint
  have hp : w.providerType = typeOf provider.mod := by simp [typeOf, w.providerValidation]
  have hs : w.consumerType = typeOf socket.mod := by simp [typeOf, w.consumerValidation]
  refine ⟨w, footprint, hw, ?_, ?_, ?_, ?_⟩
  · rw [hp, hs]
    kernel_rfl
  all_goals kernel_rfl

theorem matching : (graph, merged) ∈ sameRouting "env" provider socket := by
  obtain ⟨w, hw⟩ := core_footprint
  exact ⟨w, footprint, routing, hw, by kernel_rfl, by kernel_rfl⟩

/-- Restrict the source link to the existing input pair. WAC is deterministic
on the decoded inputs, as are the local read-back translations. -/
theorem transport :
    Forth (guardInputs {(providerBytes, socketBytes)} (componentPlug document)) (coreLink "env")
      providerTranslation socketTranslation (sameRouting "env" provider socket) := by
  rintro ⟨p, s⟩ ⟨p', s'⟩ g ⟨hpair, pkgP, pkgS, pNames, sNames, hP, hS, hg⟩ ⟨hp, hs⟩
  change (p, s) = (providerBytes, socketBytes) at hpair
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
  have hp_eq : p' = provider := projects_unique hp translations.1
  have hs_eq : s' = socket := projects_unique hs translations.2
  subst p'
  subst s'
  change Wac.TypeOf.decodeAnyX providerBytes = .ok (pkgP, pNames) at hP
  change Wac.TypeOf.decodeAnyX socketBytes = .ok (pkgS, sNames) at hS
  have hP' : providerPackage = pkgP := congrArg Prod.fst (Except.ok.inj (dbl_pkg.symm.trans hP))
  have hS' : socketPackage = pkgS := congrArg Prod.fst (Except.ok.inj (quad_pkg.symm.trans hS))
  subst pkgP
  subst pkgS
  have hg' : graph = g := Except.ok.inj (graph_receipt.symm.trans (Relational.Component.link_iff.mp hg))
  subst g
  exact ⟨merged, core_link, matching⟩

theorem mismatch :
    (mismatchedBytes, mismatchProvider) ∈ providerTranslation ∧
      mismatchProvider.mod = provider.mod ∧
      mismatchProvider.package.exports.lookup "is-odd" = some dblKind ∧
      Wac.elabDoc mismatchPackages document = .error (.mismatchedInstantiationArg "is-odd") ∧
      ∀ g, ((mismatchedBytes, socketBytes), g) ∉ componentPlug document := by
  have he : Wac.elabDoc mismatchPackages document =
      .error (.mismatchedInstantiationArg "is-odd") := by kernel_rfl
  refine ⟨?_, by kernel_rfl, by kernel_rfl, he, ?_⟩
  · exact ⟨mismatchSimple, mismatchPackage, [], mismatch_read, mismatch_pkg, rfl⟩
  · rintro g ⟨pkgP, pkgS, pNames, sNames, hP, hS, hg⟩
    change Wac.TypeOf.decodeAnyX mismatchedBytes = .ok (pkgP, pNames) at hP
    change Wac.TypeOf.decodeAnyX socketBytes = .ok (pkgS, sNames) at hS
    have hP' : mismatchPackage = pkgP := congrArg Prod.fst (Except.ok.inj (mismatch_pkg.symm.trans hP))
    have hS' : socketPackage = pkgS := congrArg Prod.fst (Except.ok.inj (quad_pkg.symm.trans hS))
    subst pkgP
    subst pkgS
    have ok : Wac.elabDoc mismatchPackages document = .ok g :=
      Relational.Component.link_iff.mp hg
    rw [ok] at he
    contradiction

#print axioms readback
#print axioms transport
#print axioms mismatch

end Silmaril.Proofs.Wasm.Link.JcoRef.Fixture
