module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.CombinedCallDelete.Payload
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.CombinedCallDelete.Transport
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSortCall
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSortLayoutBoxSubtypeExample

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.Payload

open Iris
open Silmaril.Semantics.Rust.RustBelt
open Silmaril.Semantics.Rust.RustBelt.CPS
open Silmaril.Semantics.Rust.RustBelt.CPS.Typing
open Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation
open Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.Payload
open Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
open Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LayoutBoxSubtypeExample
open Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort

variable {GF : BundledGFunctors} [TypeG GF]

theorem source_interp (env : Env GF Scope) (ambient : SignatureType Lifetime.Lft) (short' long' : Lifetime.Lft)
    (rel : EnvRelation env ambient short' long') :
    (sourceType.interp env).ty = (sourceCore ambient long').interp := by
  change Packed.packedProduct
      [(env.lookup (Var.here (s := .type))).ty,
       Packed.sharedRef (env.resolveLft long) intPacked] = _
  rw [rel.ambient, rel.long]
  rfl

theorem target_interp (env : Env GF Scope) (ambient : SignatureType Lifetime.Lft) (short' long' : Lifetime.Lft)
    (rel : EnvRelation env ambient short' long') :
    (targetType.interp env).ty = (targetCore ambient short').interp := by
  change Packed.packedProduct
      [(env.lookup (Var.here (s := .type))).ty,
       Packed.sharedRef (env.resolveLft short) intPacked] = _
  rw [rel.ambient, rel.short]
  rfl

noncomputable def concreteShort : Lifetime.Lft := ({Pos.xH} : Lifetime.Lft)

noncomputable def concreteLong : Lifetime.Lft := ({Pos.xO Pos.xH} : Lifetime.Lft)

def concreteValue : Value := .lit (.loc ⟨0, 0⟩)

noncomputable def concreteEnv : Env GF Scope :=
  let e0 : Env GF [] := Env.empty
  let e1 := e0.extend (s := .lft) concreteLong
  let e2 := e1.extend (s := .lft) concreteShort
  let e3 := e2.extend (s := .val) concreteValue
  let e4 := e3.extend (s := .val) concreteValue
  let e5 := e4.extend (s := .val) concreteValue
  let e6 := e5.extend (s := .val) concreteValue
  e6.extend (s := .type) (TypeMeaning.withoutRequirements (GF := GF) intPacked)

theorem concrete_env_relation :
    EnvRelation (GF := GF) concreteEnv (.layout .integer) concreteShort concreteLong := by
  refine ⟨?_, ?_, ?_⟩ <;> rfl

theorem concrete_source_interp :
    (sourceType.interp (GF := GF) concreteEnv).ty =
      (sourceCore (.layout .integer) concreteLong).interp := by
  exact source_interp concreteEnv (.layout .integer) concreteShort concreteLong concrete_env_relation

theorem concrete_target_interp :
    (targetType.interp (GF := GF) concreteEnv).ty =
      (targetCore (.layout .integer) concreteShort).interp := by
  exact target_interp concreteEnv (.layout .integer) concreteShort concreteLong concrete_env_relation

theorem concrete_payload_transport_obstruction :
    ¬ OpenOwnedLayout Scope sourceType (.sum [.unit]) :=
  subtype_payload_outside_owned_bridge

theorem path_owned_context_interp (env : Env GF Scope) (roles : RoleValues)
    (ambient : SignatureType Lifetime.Lft) (short' long' : Lifetime.Lft)
    (rel : PathOwnedRelation env roles ambient short' long') :
    LayoutResources.interp env input =
      Context.interp (GF := GF) (roleEnvironment roles)
        (ownedPayloadContext ambient short' long') := by
  change [LayoutResource.interp env callable, LayoutResource.interp env linear,
      LayoutResource.interp env (argumentPath.hasty (.box sourceType))] = _
  rw [rel.callable, rel.frame, rel.source]
  simp only [Context.interp, roleEnvironment, ownedPayloadContext, ownedLinearSlot,
    ownedSourceSlot, Slot.entry, List.map]
  have hc : Environment.close (roleEnvironment roles) (.var "moveBox") = roles.callee.toExpr := by
    exact rel.namedCallee
  have hf : Environment.close (roleEnvironment roles) (.var "frame") = roles.unrelated.toExpr := by
    exact rel.namedFrame
  have ha : Environment.close (roleEnvironment roles) (.var "arg") = roles.argument.toExpr := by
    exact rel.namedArgument
  change _ = [TypeCtxEntry.hasty (Environment.close (roleEnvironment roles) (.var "moveBox")) _,
    TypeCtxEntry.hasty (Environment.close (roleEnvironment roles) (.var "frame")) _,
    TypeCtxEntry.hasty (Environment.close (roleEnvironment roles) (.var "arg")) _]
  rw [hc, hf, ha]

theorem path_owned_residual_interp (env : Env GF Scope) (roles : RoleValues)
    (ambient : SignatureType Lifetime.Lft) (short' long' : Lifetime.Lft)
    (rel : PathOwnedRelation env roles ambient short' long') :
    LayoutResources.interp env frame =
      Context.interp (GF := GF) (roleEnvironment roles)
        (ownedResidualContext ambient short' long') := by
  change [LayoutResource.interp env callable, LayoutResource.interp env linear] = _
  rw [rel.callable, rel.frame]
  simp only [Context.interp, roleEnvironment, ownedResidualContext, ownedLinearSlot,
    Slot.entry, List.map]
  have hc : Environment.close (roleEnvironment roles) (.var "moveBox") = roles.callee.toExpr := by
    exact rel.namedCallee
  have hf : Environment.close (roleEnvironment roles) (.var "frame") = roles.unrelated.toExpr := by
    exact rel.namedFrame
  change _ = [TypeCtxEntry.hasty (Environment.close (roleEnvironment roles) (.var "moveBox")) _,
    TypeCtxEntry.hasty (Environment.close (roleEnvironment roles) (.var "frame")) _]
  rw [hc, hf]

theorem path_owned_target_interp (env : Env GF Scope) (roles : RoleValues)
    (ambient : SignatureType Lifetime.Lft) (short' long' : Lifetime.Lft)
    (rel : PathOwnedRelation env roles ambient short' long') :
    LayoutResources.interp env [argumentPath.hasty (.box targetType)] =
      Context.interp (GF := GF) (roleEnvironment roles)
        [(.var "arg", ownedTargetSlot ambient short')] := by
  change [LayoutResource.interp env (argumentPath.hasty (.box targetType))] = _
  rw [rel.target]
  simp only [Context.interp, roleEnvironment, ownedTargetSlot, Slot.entry, List.map]
  exact congrArg (fun p => [TypeCtxEntry.hasty p (ownedTargetSlot ambient short').own]) rel.namedArgument

theorem path_owned_layout_extract_named
    (layout : LayoutExtract external locals (site.inputs signature) input frame)
    (env : Env GF Scope) (roles : RoleValues)
    (ambient : SignatureType Lifetime.Lft) (short' long' : Lifetime.Lft)
    (rel : PathOwnedRelation env roles ambient short' long') :
    TypeCtxExtractCtx (Edges.interp env external) (LocalLifetimes.interp env locals)
      (Context.interp (GF := GF) (roleEnvironment roles)
        [(.var "arg", ownedTargetSlot ambient short')])
      (Context.interp (GF := GF) (roleEnvironment roles)
        (ownedPayloadContext ambient short' long'))
      (Context.interp (GF := GF) (roleEnvironment roles)
        (ownedResidualContext ambient short' long')) := by
  have extracted := layout.interp env
  rw [Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LayoutBoxSubtypeExample.site_inputs_singleton] at extracted
  rw [path_owned_target_interp env roles ambient short' long' rel,
    path_owned_context_interp env roles ambient short' long' rel,
    path_owned_residual_interp env roles ambient short' long' rel] at extracted
  exact extracted

theorem selected_payload_scheme_instantiate (short' : Lifetime.Lft) :
    SignatureScheme.instantiate (selectedPayloadScheme (.layout .integer)) #v[short'] =
      payloadSignature (.layout .integer) short' short' := by
  simp [selectedPayloadScheme, payloadSignature, SignatureScheme.instantiate,
    SignatureArgument.mapLifetime, SignatureType.mapLifetime, SignatureType.mapFields,
    LifetimeRef.resolve]

theorem path_owned_layout_extract_semantic
    (layout : LayoutExtract external locals (site.inputs signature) input frame)
    (env : Env GF Scope) :
    TypeCtxExtractCtx (Edges.interp env external) (LocalLifetimes.interp env locals)
      (LayoutResources.interp env (site.inputs signature))
      (LayoutResources.interp env input) (LayoutResources.interp env frame) :=
  layout.interp env

theorem path_owned_layout_extract_bridge
    (layout : LayoutExtract external locals (site.inputs signature) input frame)
    (env : Env GF Scope) (roles : RoleValues)
    (ambient : SignatureType Lifetime.Lft) (short' long' : Lifetime.Lft)
    (rel : PathOwnedRelation env roles ambient short' long') :
    TypeCtxExtractCtx (Edges.interp env external) (LocalLifetimes.interp env locals)
      (LayoutResources.interp env (site.inputs signature))
      (LayoutResources.interp env input) (LayoutResources.interp env frame) ∧
      LayoutResources.interp env input =
        Context.interp (GF := GF) (roleEnvironment roles)
          (ownedPayloadContext ambient short' long') := by
  exact ⟨path_owned_layout_extract_semantic layout env, path_owned_context_interp env roles ambient short' long' rel⟩


theorem source_target_width (ambient : SignatureType Lifetime.Lft) (short' long' : Lifetime.Lft) :
    (sourceCore ambient long').width = (targetCore ambient short').width := by
  cases ambient <;> rfl

theorem source_target_contents_width (ambient : SignatureType Lifetime.Lft) (short' long' : Lifetime.Lft) :
    (Contents.ofCore (sourceCore ambient long')).width =
      (Contents.ofCore (targetCore ambient short')).width := by
  rw [core_contents_width, core_contents_width, source_target_width]

theorem source_target_shared_indices (ambient : SignatureType Lifetime.Lft) (short' long' : Lifetime.Lft) :
    sourceCore ambient long' = .product [ambient.toCore, .shared long' (.layout .integer)] ∧
      targetCore ambient short' = .product [ambient.toCore, .shared short' (.layout .integer)] :=
  ⟨rfl, rfl⟩

theorem source_target_core_subtype (L : LocalCtx) (E : ExternalCtx)
    (ambient : SignatureType Lifetime.Lft) (short' long' : Lifetime.Lft)
    (incl : LifetimeInclusion L E short' long') :
    CoreSubtype L E (sourceCore ambient long') (targetCore ambient short') := by
  apply CoreSubtype.product
  exact .cons (.refl ambient.toCore) (.cons (.shared incl (.refl _)) .nil)

theorem payload_owned_extract (ambient : SignatureType Lifetime.Lft) (short' long' : Lifetime.Lft) :
    ExtractInputs
      [(.var "moveBox", .function (.fixed (payloadSignature ambient short' long'))),
       (.var "frame", .whole (.uninit 2)),
       (.var "arg", .whole (Contents.ofCore (sourceCore ambient long')))]
      [(.var "arg", .whole (Contents.ofCore (sourceCore ambient long')))]
      [(.var "moveBox", .function (.fixed (payloadSignature ambient short' long'))),
       (.var "frame", .whole (.uninit 2))] := by
  exact ExtractInputs.cons (.perm ((List.Perm.cons _ (.swap _ _ _)).trans (.swap _ _ _))) .nil

theorem payload_result_delete
    {L : LocalCtx} {E : ExternalCtx} {rest : OwnedDerivation.Context} {next : Expr}
    {ambient : SignatureType Lifetime.Lft} {short' : Lifetime.Lft}
    (bound : "result" ∈ ("result" :: "moveBox" :: "frame" :: "arg" :: "return" :: []))
    (tail : Body "return" L ["result", "moveBox", "frame", "arg", "return"] rest next [] L
      (.core (.product [ambient, .shared short' (.layout .integer)])) E)
    (take : Extract (.var "result") (.whole (Contents.ofCore (targetCore ambient short')))
      [(.var "result", .whole (Contents.ofCore (targetCore ambient short')))] rest) :
    Body "return" L ["result", "moveBox", "frame", "arg", "return"]
      [(.var "result", .whole (Contents.ofCore (targetCore ambient short')))]
      (.letIn .anon
        (deleteExpr ((Contents.ofCore (targetCore ambient short')).width : Int) (.var "result")) next)
      [] L (.core (.product [ambient, .shared short' (.layout .integer)])) E := by
  exact Body.delete bound take tail

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.Payload
