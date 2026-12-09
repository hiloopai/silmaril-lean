module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.CombinedCallDelete.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.CallClient.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.CombinedCallDelete.Transport
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.CombinedCallDelete.Payload
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.OwnerConversion.Example.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivationPayload

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation

open Iris Iris.ProgramLogic
open Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
open Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LayoutBoxSubtypeExample

variable {GF : BundledGFunctors} [TypeG GF]
variable {Δ : List OpenSort.VarSort}

theorem boxed_call_delete_source : MainDerivation "return" boxedCallDeleteBody := by
  intro parent
  unfold boxedCallDeleteBody
  apply Body.new (n := 1) (by decide)
  apply Body.sumUnit (variants := [.unit]) (tag := 0) (by decide) rfl (.refl _)
  apply Body.new (n := 2) (by decide)
  apply Body.letFunction #v["input"] (.fixed moveBoxSignature) (by decide) (by decide) (by decide)
  · intro _ κ
    simp [moveBoxSignature, Signature.slots, SignatureScheme.instantiate, SignatureArgument.contents, argumentContext]
    unfold moveBoxFunctionBody
    apply Body.new (n := 1) (by decide)
    apply Body.move (dst := "moved") (src := "input") (ty := .initialized (.sum [.unit]))
      (by decide) (by decide) (.refl _)
    apply Body.delete (ty := .uninit 1) (by decide) (.perm (.swap _ _ _))
    exact Body.returnBox (by decide) (by decide) (.perm (.refl _))
  · apply Body.letCallDelete (rest := [(.var "moveBox", .function (.fixed moveBoxSignature)),
      (.var "frame", .whole (.uninit 2))])
      (.fixed moveBoxSignature) () #v["arg"] (by decide) (by decide) (by decide)
      (by simp) (by simp) (by simp)
    · intro κ mem
      have eq : κ = parent := by simpa using mem
      subst κ
      exact .fromParents List.mem_cons_self (by simp)
    · simp [moveBoxSignature, Signature.borrowLifetimes, SignatureScheme.instantiate, SignatureArgument.lifetime]
    · exact call_outlives_nil _ _
    · simpa [moveBoxSignature, Signature.slots, SignatureScheme.instantiate, SignatureArgument.contents, argumentContext] using
        (BoxFrameShape.owned_unit packedUnitShape :
          ExtractInputs _ [(.var "arg", .whole (.initialized (.sum [.unit])))] _)
    · apply Body.delete (scope := ["result", "moveBox", "frame", "arg", "return"])
        (T := [(.var "result", .whole (.initialized (.sum [.unit]))),
          (.var "moveBox", .function (.fixed moveBoxSignature)), (.var "frame", .whole (.uninit 2))])
        (rest := [(.var "moveBox", .function (.fixed moveBoxSignature)),
          (.var "frame", .whole (.uninit 2))]) (p := "result")
        (ty := .initialized (.sum [.unit])) (by decide) (.perm (.refl _))
      apply Body.delete (scope := ["result", "moveBox", "frame", "arg", "return"])
        (T := [(.var "moveBox", .function (.fixed moveBoxSignature)), (.var "frame", .whole (.uninit 2))])
        (rest := [(.var "moveBox", .function (.fixed moveBoxSignature))]) (p := "frame")
        (ty := .uninit 2) (by decide) (.perm (.swap _ _ _))
      apply Body.forgetFunction (p := .var "moveBox") (scheme := .fixed moveBoxSignature)
        (.perm (.refl _))
      apply Body.new (n := 0) (by decide)
      exact Body.jump (ty := .uninit 0) (by decide) (by decide) (.inr rfl) (.refl _)

/-- The represented source expression is checked by the inductive Body rules. -/
theorem combined_source : MainDerivation "return" boxedCallDeleteBody :=
  boxed_call_delete_source

/-! Narrow syntax correspondence for the shared call core. Layout `call`
lowers to `callPaths`, while the owned `Body.call` constructor lowers to
`callTo`. For a closed continuation value these expressions are definitionally
the same wrapper. -/
theorem owned_call_layout_expression (p : Expr) (ps : List Expr) (k : Value) :
    Typing.callTo p ps k.toExpr = callPaths p ps k := rfl

theorem layout_call_index_bridge (env : Env GF LayoutBoxSubtypeExample.Scope) :
    (site.code.interp env) =
      callPaths (site.callee.interp env)
        (site.args.toList.map (LayoutPath.interp env)) (env.resolveVal site.target) := rfl

theorem layout_call_argument_bridge (env : Env GF LayoutBoxSubtypeExample.Scope) :
    (site.inputs signature).interp env =
      callPathInputs (signature.interp env (site.selected.map env.resolveLft))
        (site.args.toList.map (LayoutPath.interp env)) :=
  LayoutCallSite.inputs_interp site signature env

theorem layout_call_result_bridge (env : Env GF LayoutBoxSubtypeExample.Scope) (r : Value) :
    (site.result signature).interp (env.extend (s := .val) r) =
      .hasty r.toExpr (packedBox (signature.interp env (site.selected.map env.resolveLft)).result) :=
  LayoutCallSite.result_interp site signature env r

/-- The #7416 layout extraction and actual-result transfer used by the
boxed-call half of the combined proof. -/
theorem combined_extraction : LayoutExtract external locals (site.inputs signature) input frame :=
  LayoutBoxSubtypeExample.extraction

theorem combined_transfer : OpenSort.LayoutIncl
    (external.replace Substitution.weakenVal) (locals.replace Substitution.weakenVal)
    (site.result signature :: frame.subst Substitution.weakenVal) contract.demand :=
  LayoutBoxSubtypeExample.transfer

/-- The post-return delete instruction checks the full returned allocation
width. Its source substitution is covered by the layout judgment substitution
theorem inherited from the open derivation. -/
theorem combined_delete : returnedDelete.Valid GF :=
  LayoutBoxSubtypeExample.return_delete_valid

theorem combined_delete_subst (σ : OpenSort.Substitution
    LayoutBoxSubtypeExample.ReturnScope Δ) :
    (returnedDelete.subst σ).Valid GF :=
  combined_delete.subst σ

theorem combined_package : CombinedCallDelete (GF := GF) where
  source := boxed_call_delete_source
  extraction := LayoutBoxSubtypeExample.extraction
  transfer := LayoutBoxSubtypeExample.transfer
  deleteWidths := fun _ => ⟨rfl, rfl⟩

theorem letCallDelete_constructor_checked {ret returnL returnTy external current localCont n scope T rest fn out next}
    (scheme : FunctionScheme n) (selected : scheme.Parameter) (args : Vector String n)
    (fresh : out ∉ scope) (labelFresh : "_k" ∉ scope) (distinct : out ≠ "_k") (fnBound : fn ∈ scope)
    (bound : ∀ p ∈ args.toList, p ∈ scope)
    (known : (.var fn, .function scheme) ∈ T)
    (live : ∀ κ ∈ current.map Prod.fst, CallLifetime current κ external)
    (borrowsLive : (scheme.instantiate selected).borrowLifetimes ⊆ current.map Prod.fst)
    (declared : CallOutlives current external (scheme.instantiate selected).requiredOutlives)
    (take : ExtractInputs T (argumentContext args (scheme.instantiate selected).slots) rest)
    (cleanup : Body ret returnL (out :: scope)
      ((.var out, .whole (scheme.instantiate selected).result.contents) :: rest)
      (.letIn .anon (deleteExpr ((scheme.instantiate selected).result.contents.width : Int) (.var out)) next)
      localCont current returnTy external) :
    Body ret returnL scope T
      (Typing.letCall (.var fn) (args.toList.map Expr.var) (.named out)
        (.letIn .anon (deleteExpr ((scheme.instantiate selected).result.contents.width : Int) (.var out)) next))
      localCont current returnTy external :=
  Body.letCallDelete scheme selected args fresh labelFresh distinct fnBound bound known live borrowsLive declared take cleanup

/-- The checked client reaches the frozen entry adequacy theorem. -/
theorem combined_sound {reached : Config}
    (reach : Reaches ([entry (mainValue combined_source)], Heap.empty) reached) :
    NonracingThreadpool reached.1 reached.2 ∧
      ∀ thread ∈ reached.1, PrimStep.NotStuck (thread, reached.2) :=
  main_sound combined_source reach

namespace Payload

open Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.Payload

noncomputable def concreteWitnessShort : Lifetime.Lft :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.Payload.concreteShort

noncomputable def concreteWitnessLong : Lifetime.Lft :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.Payload.concreteLong

noncomputable def concreteWitnessEnv : Env GF LayoutBoxSubtypeExample.Scope :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.Payload.concreteEnv

theorem concreteWitness_relation :
    EnvRelation (GF := GF) concreteWitnessEnv (.layout .integer)
      concreteWitnessShort concreteWitnessLong :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.Payload.concrete_env_relation

theorem concreteWitness_source_interp :
    (LayoutBoxSubtypeExample.sourceType.interp (GF := GF) concreteWitnessEnv).ty =
      (sourceCore (.layout .integer) concreteWitnessLong).interp :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.Payload.concrete_source_interp

theorem concreteWitness_target_interp :
    (LayoutBoxSubtypeExample.targetType.interp (GF := GF) concreteWitnessEnv).ty =
      (targetCore (.layout .integer) concreteWitnessShort).interp :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.Payload.concrete_target_interp

theorem concreteWitness_transport_obstruction :
    ¬ OpenOwnedLayout LayoutBoxSubtypeExample.Scope LayoutBoxSubtypeExample.sourceType (.sum [.unit]) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.Payload.concrete_payload_transport_obstruction

theorem path_owned_context_interp (env : Env GF LayoutBoxSubtypeExample.Scope)
    (roles : RoleValues) (ambient : SignatureType Lifetime.Lft) (short' long' : Lifetime.Lft)
    (rel : PathOwnedRelation env roles ambient short' long') :
    LayoutResources.interp env LayoutBoxSubtypeExample.input =
      Context.interp (GF := GF) (roleEnvironment roles)
        (ownedPayloadContext ambient short' long') :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.Payload.path_owned_context_interp
    env roles ambient short' long' rel

theorem path_owned_layout_extract_semantic
    (layout : LayoutExtract external locals (site.inputs signature) input frame)
    (env : Env GF LayoutBoxSubtypeExample.Scope) :
    TypeCtxExtractCtx (Edges.interp env external) (LocalLifetimes.interp env locals)
      (LayoutResources.interp env (site.inputs signature))
      (LayoutResources.interp env input) (LayoutResources.interp env frame) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.Payload.path_owned_layout_extract_semantic
    layout env

theorem path_owned_layout_extract_bridge
    (layout : LayoutExtract external locals (site.inputs signature) input frame)
    (env : Env GF LayoutBoxSubtypeExample.Scope) (roles : RoleValues)
    (ambient : SignatureType Lifetime.Lft) (short' long' : Lifetime.Lft)
    (rel : PathOwnedRelation env roles ambient short' long') :
    TypeCtxExtractCtx (Edges.interp env external) (LocalLifetimes.interp env locals)
      (LayoutResources.interp env (site.inputs signature))
      (LayoutResources.interp env input) (LayoutResources.interp env frame) ∧
      LayoutResources.interp env input =
        Context.interp (GF := GF) (roleEnvironment roles)
          (ownedPayloadContext ambient short' long') :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.Payload.path_owned_layout_extract_bridge
    layout env roles ambient short' long' rel

theorem path_owned_layout_extract_named
    (layout : LayoutExtract external locals (site.inputs signature) input frame)
    (env : Env GF LayoutBoxSubtypeExample.Scope) (roles : RoleValues)
    (ambient : SignatureType Lifetime.Lft) (short' long' : Lifetime.Lft)
    (rel : PathOwnedRelation env roles ambient short' long') :
    TypeCtxExtractCtx (Edges.interp env external) (LocalLifetimes.interp env locals)
      (Context.interp (GF := GF) (roleEnvironment roles)
        [(.var "arg", ownedTargetSlot ambient short')])
      (Context.interp (GF := GF) (roleEnvironment roles)
        (ownedPayloadContext ambient short' long'))
      (Context.interp (GF := GF) (roleEnvironment roles)
        (ownedResidualContext ambient short' long')) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.Payload.path_owned_layout_extract_named
    layout env roles ambient short' long' rel

theorem selected_payload_scheme_instantiate (short' : Lifetime.Lft) :
    SignatureScheme.instantiate (selectedPayloadScheme (.layout .integer)) #v[short'] =
      payloadSignature (.layout .integer) short' short' :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.Payload.selected_payload_scheme_instantiate short'

theorem source_interp (env : Env GF LayoutBoxSubtypeExample.Scope)
    (ambient : SignatureType Lifetime.Lft) (short' long' : Lifetime.Lft)
    (rel : EnvRelation env ambient short' long') :
    (LayoutBoxSubtypeExample.sourceType.interp env).ty = (sourceCore ambient long').interp :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.Payload.source_interp env ambient short' long' rel

theorem target_interp (env : Env GF LayoutBoxSubtypeExample.Scope)
    (ambient : SignatureType Lifetime.Lft) (short' long' : Lifetime.Lft)
    (rel : EnvRelation env ambient short' long') :
    (LayoutBoxSubtypeExample.targetType.interp env).ty = (targetCore ambient short').interp :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.Payload.target_interp env ambient short' long' rel

theorem source_target_width (ambient : SignatureType Lifetime.Lft) (short' long' : Lifetime.Lft) :
    (sourceCore ambient long').width = (targetCore ambient short').width :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.Payload.source_target_width ambient short' long'

theorem source_target_contents_width (ambient : SignatureType Lifetime.Lft) (short' long' : Lifetime.Lft) :
    (Contents.ofCore (sourceCore ambient long')).width =
      (Contents.ofCore (targetCore ambient short')).width :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.Payload.source_target_contents_width ambient short' long'

theorem source_target_core_subtype (L : LocalCtx) (E : ExternalCtx)
    (ambient : SignatureType Lifetime.Lft) (short' long' : Lifetime.Lft)
    (incl : LifetimeInclusion L E short' long') :
    CoreSubtype L E (sourceCore ambient long') (targetCore ambient short') :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.Payload.source_target_core_subtype
    L E ambient short' long' incl

theorem payload_owned_extract (ambient : SignatureType Lifetime.Lft) (short' long' : Lifetime.Lft) :
    ExtractInputs
      [(.var "moveBox", .function (.fixed (payloadSignature ambient short' long'))),
       (.var "frame", .whole (.uninit 2)),
       (.var "arg", .whole (Contents.ofCore (sourceCore ambient long')))]
      [(.var "arg", .whole (Contents.ofCore (sourceCore ambient long')))]
      [(.var "moveBox", .function (.fixed (payloadSignature ambient short' long'))),
       (.var "frame", .whole (.uninit 2))] :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.Payload.payload_owned_extract ambient short' long'

end Payload

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation
