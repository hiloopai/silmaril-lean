module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Function.SharedCapture.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Context.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.LifetimeInclusion.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Equalization.Transport.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Aggregate.Copy.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.BoxAccess.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Traits.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Unique.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.SharedCaptureExample

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.OpenSort CPS.Typing.OpenSort.SharedCaptureExample
open Iris Iris.BI Lifetime Packed

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)
set_option backward.isDefEq.respectTransparency false

theorem read_body_with_copy (payload : Ty Scope)
    (single : ∀ env : Env GF Scope, (payload.interp env).ty.size = 1)
    (copy : ∀ env : Env GF Scope, PackedCopy (payload.interp env).ty) :
    closure.BodyValid signature [] (resourcesFor payload) GF := by
  intro env selected fresh self ret args
  obtain ⟨arg, args_eq⟩ := List.length_eq_one_iff.mp (Vector.length_toList (xs := args))
  let ty := (payload.interp env).ty
  let κ := env.resolveLft loan
  let fp := signature.interp env selected
  let E := fp.external fresh ++ Edges.interp env []
  let L : LocalCtx := [(fresh, [])]
  let K := returnCont fresh ret (packedBox fp.result)
  let p := (env.resolveVal address).toExpr
  let resume := Expr.app ret.toExpr [arg.toExpr]
  let box : TypeCtxEntry GF := .hasty arg.toExpr (packedBox fp.result)
  let refOwn := (sharedRef κ ty).own
  let view : TypeCtxEntry GF := .hasty p refOwn
  have code : closure.instantiate env self ret args = .letIn .anon (.read .na1 p) resume := by
    have fixed (v : Value) (name : String) (replacement : Expr) :=
      subst_eq_self_of_closed _ name replacement v.closed (by simp)
    simp [FunctionIntro.instantiate, FunctionIntro.closedBody, closeCaptures, closure, args_eq,
      Expr.letIn, Expr.substValues, Expr.substList, Expr.substBinder, Expr.subst, Expr.substEach,
      Binder.names, Binder.name?, p, resume, fixed]
  have input : functionInputs fp args = [box] := by
    unfold functionInputs
    rw [args_eq]
    simp only [fp, CallSignature.interp, signature, functionParams, Vector.toList_map, Types.interp,
      Vector.toList_cast, Vector.toList_append]
    rfl
  have edge : (fresh, κ) ∈ E := by
    refine List.mem_append_left _ ?_
    exact List.mem_cons_self
  have alive : LocalLifetimeAlive (GF := GF) E L κ :=
    lctx_lft_alive_incl E L
      (lctx_lft_alive_local E L fresh [] List.mem_cons_self (fun _ member => nomatch member))
      (OwnedDerivation.lifetime_inclusion_interp E (fun _ h => h) (.externalEdge edge))
  have closed : resume.Closed (Binder.names [.anon]) := by
    simp [resume, Expr.Closed, Expr.isClosed, Expr.areClosed, Binder.names, Binder.name?,
      show ret.toExpr.isClosed [] = true from ret.closed,
      show arg.toExpr.isClosed [] = true from arg.closed]
  have extract : TypeCtxExtractHasty E L p refOwn [box, view] [box] :=
    tctx_extract_hasty_further E L p _ box (tctx_extract_hasty_here_eq E L p p _ [] rfl)
  have sized : OwnershipHasSize ty.own 1 :=
    Eq.mp (congrArg (OwnershipHasSize ty.own) (single env)) (owned_size ty)
  have read := OwnedDerivation.type_deref_one_instr E L refOwn ty.own refOwn sized
    (Packed.read_shr E L κ ty (copy env) alive) p
  change ⊢ typedBody E L [K] (functionInputs fp args ++ (resourcesFor payload).interp env) _
  rw [code, input]
  change ⊢ typedBody E L [K] [box, view] (.letIn .anon (.read .na1 p) resume)
  iapply type_let E L [K] [box, view] [box] [view] _ .anon (.read .na1 p) resume closed read extract
  iintro %v
  have keepBox : TypeCtxIncl E L [view, .hasty v.toExpr ty.own, box] [box] := by
    intro tid q
    iintro _ _ HL HT
    imodintro
    iframe HL
    iunfold typeCtx at HT
    icases HT with ⟨_, Hrest⟩
    iunfold typeCtx at Hrest
    icases Hrest with ⟨_, Hbox⟩
    iexact Hbox
  exact (typed_body_jump E [K] K (Vector.singleton arg) List.mem_cons_self).trans
    (typed_body_tctx_incl E L [K] keepBox resume)

theorem read_body : closure.BodyValid signature [] resources GF :=
  read_body_with_copy .boolean (fun _ => rfl) (HasTrait.boolean (trait := .copy)).sound_unconditional

private theorem open_reference_sync_rejected : ¬ HasTrait [] .sync (.shared loan outer) := by
  intro checked
  cases checked with
  | sharedSync base => cases base with | var member => nomatch member

theorem copy_reference_insufficient : ¬ CaptureTy Scope (.shared loan (.shared loan outer)) := by
  intro checked
  cases checked with
  | shared sync => exact open_reference_sync_rejected sync
  | traits _ send => cases send with | sharedSend sync => exact open_reference_sync_rejected sync

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.SharedCaptureExample
