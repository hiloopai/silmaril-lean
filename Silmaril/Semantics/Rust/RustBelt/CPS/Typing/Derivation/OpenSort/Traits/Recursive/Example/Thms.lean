module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Traits.Recursive.Example.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Traits.Recursive.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSortRecursiveTraitExample
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Recursive.Traits.Thms

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.RecursiveTraitExample

open Iris Packed

variable {GF : BundledGFunctors} [TypeG GF]

theorem copy_body : RecursiveBodyHasTrait ambient [.copy] .copy body parameters :=
  .product (.cons (.var (by simp [TraitContext.withSelf, ambient])) (.cons (.sharedCopy _ _) .nil))

theorem send_body : RecursiveBodyHasTrait ambient [.send, .sync] .send body parameters :=
  .product (.cons (.var (by simp [TraitContext.withSelf, ambient]))
    (.cons (.sharedSend (.var (List.mem_cons_of_mem _ List.mem_cons_self))) .nil))

theorem sync_body : RecursiveBodyHasTrait ambient [.sync] .sync body parameters :=
  .product (.cons (.var (by simp [TraitContext.withSelf, ambient]))
    (.cons (.sharedSync (.var List.mem_cons_self)) .nil))

theorem send_only_rejected : ¬ RecursiveBodyHasTrait ambient [.send] .send body parameters :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.RecursiveTraitExample.send_only_rejected

theorem recursive_copy (env : Env GF Scope) (available : ambient.Satisfied env) :
    PackedCopy (recursive.interp env).ty :=
  Ty.recursiveOpen_copy guarded copy_body env available

theorem recursive_send_sync (env : Env GF Scope) (available : ambient.Satisfied env) :
    Send (recursive.interp env).ty ∧ Sync (recursive.interp env).ty :=
  Ty.recursiveOpen_send_sync guarded send_body sync_body env available

/-- Use the derived Sync trait to transport a shared view of the fixed type. -/
theorem recursive_reference_send (env : Env GF Scope) (available : ambient.Satisfied env) :
    Send (sharedRef (env.resolveLft lifetime) (recursive.interp env).ty) :=
  shr_send _ _ (recursive_send_sync env available).2

/-- The original single-self grammar uses the same fixed interpretation
as its parameter-free embedding. -/
theorem embedded_send_sync (env : Env GF Scope) :
    Send ((Ty.recursiveData embedded embeddedGuard).interp env).ty ∧
      Sync ((Ty.recursiveData embedded embeddedGuard).interp env).ty :=
  Ty.recursiveOpen_data embedded embeddedGuard .nil env ▸
    Ty.recursiveOpen_send_sync (ambient := []) (.data embeddedGuard)
      (.sharedSend (.var (List.mem_cons_of_mem _ List.mem_cons_self)))
      (.sharedSync (.var List.mem_cons_self)) env (fun _ _ member => nomatch member)

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.RecursiveTraitExample
