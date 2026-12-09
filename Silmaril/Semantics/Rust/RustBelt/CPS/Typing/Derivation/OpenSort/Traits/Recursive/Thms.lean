module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Traits.Recursive.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Traits.Thms

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Traits.Recursive.Body.Thms

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort

open Iris Packed

variable {GF : BundledGFunctors} [TypeG GF]
variable {Γ : List VarSort} {n : Nat}

theorem RecursiveBodyHasTrait.sound {ambient : TraitContext Γ} {selfTraits : List Trait} {trait : Trait}
    {body : ParametricRecursiveBody (LftTerm Γ) n} {parameters : Types Γ n}
    (checked : RecursiveBodyHasTrait ambient selfTraits trait body parameters)
    (env : Env GF Γ) (self : TypeMeaning GF) (available : ambient.Satisfied env)
    (selfAvailable : ∀ t ∈ selfTraits, t.holds self.ty) :
    trait.holds (recursiveBodyAt body parameters (env.extend (s := .type) self)).ty :=
  openRecursiveBody_interp body parameters env self ▸
    HasTrait.sound checked (env.extend (s := .type) self) (TraitContext.withSelf_satisfied available selfAvailable)

variable {ambient : TraitContext Γ} {body : ParametricRecursiveBody (LftTerm Γ) n} {parameters : Types Γ n}

/-- Frozen [fixpoint_copy](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/fixpoint.v#L49-66). -/
theorem Ty.recursiveOpen_copy (guard : body.Guarded)
    (checked : RecursiveBodyHasTrait ambient [.copy] .copy body parameters)
    (env : Env GF Γ) (available : ambient.Satisfied env) :
    PackedCopy ((Ty.recursiveOpen body guard parameters).interp env).ty :=
  (HasTrait.recursiveCopy guard checked).sound env available

/-- Frozen [fixpoint_send](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/fixpoint.v#L68-78)
when the open Send derivation uses only self Send. -/
theorem Ty.recursiveOpen_send (guard : body.Guarded)
    (checked : RecursiveBodyHasTrait ambient [.send] .send body parameters)
    (env : Env GF Γ) (available : ambient.Satisfied env) :
    Send ((Ty.recursiveOpen body guard parameters).interp env).ty :=
  (HasTrait.recursiveSend guard checked).sound env available

/-- Frozen [fixpoint_sync](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/fixpoint.v#L80-90). -/
theorem Ty.recursiveOpen_sync (guard : body.Guarded)
    (checked : RecursiveBodyHasTrait ambient [.sync] .sync body parameters)
    (env : Env GF Γ) (available : ambient.Satisfied env) :
    Sync ((Ty.recursiveOpen body guard parameters).interp env).ty :=
  (HasTrait.recursiveSync guard checked).sound env available

/-- The shared-reference Send case may use self Sync. Justify it at
every approximant by the independently checked Sync step. -/
theorem Ty.recursiveOpen_send_sync (guard : body.Guarded)
    (sendBody : RecursiveBodyHasTrait ambient [.send, .sync] .send body parameters)
    (syncBody : RecursiveBodyHasTrait ambient [.sync] .sync body parameters)
    (env : Env GF Γ) (available : ambient.Satisfied env) :
    Send ((Ty.recursiveOpen body guard parameters).interp env).ty ∧
      Sync ((Ty.recursiveOpen body guard parameters).interp env).ty :=
  ⟨(HasTrait.recursiveSendSync guard sendBody syncBody).sound env available,
    (HasTrait.recursiveSync guard syncBody).sound env available⟩

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
