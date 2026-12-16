module

import Silmaril.SSA.SQLite.CallsABI.Nominal.Views.Examples
meta import Lean.Elab.Command

/-! Exercise the original spellings from a plain import. -/

namespace Silmaril.SSA

example (b : SQLite.CallsABI.Nominal.Body) : CallsABI.Nominal.Body := b

example : SQLite.CallsABI.lockSite.decl.target = CallsABI.Target.foreign "pthread_mutex_lock" :=
  rfl

example (t : String) : (SQLite.CallsABI.Nominal.Ty.ptr t).erase = CallsABI.Ty.ptr := rfl

-- Quoted identifiers must resolve to the same constants, including derived
-- instances, constructor theorems, and lazily generated equation names.
open Lean in
run_cmd do
  for n in [``SQLite.CallsABI.instDecidableEqTarget, ``SQLite.CallsABI.instReprSig,
      ``SQLite.CallsABI.Target.local.inj, ``SQLite.CallsABI.Ty.casesOn,
      ``SQLite.CallsABI.Nominal.Body.instDecidableWF, ``SQLite.CallsABI.Nominal.Ty.ptr.injEq,
      ``SQLite.CallsABI.Nominal.Ty.erase.eq_1, ``SQLite.CallsABI.Nominal.Vals.induct,
      ``SQLite.CallsABI.Nominal.DataPtr.metadata, ``SQLite.CallsABI.Nominal.use_void,
      ``SQLite.CallsABI.Nominal.Dialect.voidTerm, ``SQLite.CallsABI.inline_call] do
    unless (`Silmaril.SSA.CallsABI).isPrefixOf n do
      throwError "Expected a shared declaration, got {n}"

end Silmaril.SSA
