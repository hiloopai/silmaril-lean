module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Traits.PointerExample.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Traits.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.PointerTraitExample

open Silmaril.Semantics.Rust.RustBelt.CPS.Typing
open Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
open Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.PointerTraitExample
open Iris Iris.BI Packed

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

theorem capture_transport (env : Env GF Scope) (available : syncOnly.Satisfied env)
    (source receiver : NaInvPoolName) :
    typeCtx source ((captures (.var parameter)).interp env) ⊢
      typeCtx receiver ((captures (.var parameter)).interp env) := by
  let value := env.resolveVal address
  let ty := view (.var parameter)
  let own := (ty.interp env).ty.own
  have evidence : HasTrait syncOnly .send ty :=
    .sharedSend (.product (.cons (.boxSync (.uniqueSync (.var List.mem_cons_self)))
      (.cons (.ownedSync (.uniqueSync (.var List.mem_cons_self))) .nil)))
  have move := evidence.sound env available
  change typeCtx source [.hasty value.toExpr own] ⊢ typeCtx receiver [.hasty value.toExpr own]
  exact (type_ctx_value source value own).mp.trans
    ((move source receiver [value]).trans (type_ctx_value receiver value own).mpr)

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.PointerTraitExample
