module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Traits.PointerExample.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Traits.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSortPointerTraits

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.PointerTraitExample

open Iris Iris.BI Packed

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

/-- A Send assumption moves the composite's owned box and unique pointers. -/
theorem pointee_send (env : Env GF Scope) (available : sendOnly.Satisfied env) :
    Send ((pointee (.var parameter)).interp env).ty :=
  (show HasTrait sendOnly .send (pointee (.var parameter)) from
    .product (.cons (.boxSend (.uniqueSend (.var List.mem_cons_self)))
      (.cons (.ownedSend (.uniqueSend (.var List.mem_cons_self))) .nil))).sound env available

/-- Pointee Sync moves the outer shared reference at its original path
and preserves the reference value. -/
theorem capture_transport (env : Env GF Scope) (available : syncOnly.Satisfied env)
    (source receiver : NaInvPoolName) :
    typeCtx source ((captures (.var parameter)).interp env) ⊢
      typeCtx receiver ((captures (.var parameter)).interp env) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.PointerTraitExample.capture_transport
    env available source receiver

/-- Resolving the payload to Boolean gives a capture witness at every
valuation, as required by the existing S-fn interface. -/
theorem boolean_capture : CaptureContext Scope (captures .boolean) :=
  .cons (.shared (.product (.cons (.boxSync (.uniqueSync .boolean))
    (.cons (.ownedSync (.uniqueSync .boolean)) .nil)))) .nil

theorem box_copy_rejected {ty : Ty Scope} {assumptions : TraitContext Scope} :
    ¬ HasTrait assumptions .copy (.box ty) := by
  intro witness
  cases witness

theorem owned_copy_rejected {ty : Ty Scope} {assumptions : TraitContext Scope} {allocation : Nat} :
    ¬ HasTrait assumptions .copy (.owned allocation ty) := by
  intro witness
  cases witness

theorem unique_copy_rejected {ty : Ty Scope} {assumptions : TraitContext Scope} {κ : LftTerm Scope} :
    ¬ HasTrait assumptions .copy (.unique κ ty) := by
  intro witness
  cases witness

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.PointerTraitExample
