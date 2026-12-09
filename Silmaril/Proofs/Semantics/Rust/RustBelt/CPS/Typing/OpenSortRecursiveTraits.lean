module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Traits.Recursive.Body.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Recursive.Subtype.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort

open Silmaril.Semantics.Rust.RustBelt.CPS.Typing
open Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
open Iris Packed

variable {GF : BundledGFunctors} [TypeG GF]
variable {Γ : List VarSort} {n : Nat}

private theorem resolve_weaken (env : Env GF Γ) (self : TypeMeaning GF) (κ : LftTerm Γ) :
    (env.extend (s := .type) self).resolveLft (κ.rename fun i => .there i) = env.resolveLft κ := by
  cases κ <;> rfl

mutual
  private theorem interp_open_data_body (body : RecursiveBody (LftTerm Γ))
      (env : Env GF Γ) (self : TypeMeaning GF) :
      ((openDataBody body).interp (env.extend (s := .type) self)).ty =
        (body.mapLifetime env.resolveLft).interp self.ty := by
    cases body with
    | self | unit | boolean | integer => rfl
    | owned allocation body =>
      simp only [openDataBody, Ty.interp, RecursiveBody.mapLifetime, RecursiveBody.interp,
        interp_open_data_body body env self]
    | unique κ body | shared κ body =>
      simp only [openDataBody, Ty.interp, TypeMeaning.borrowed, RecursiveBody.mapLifetime, RecursiveBody.interp,
        resolve_weaken env self κ, interp_open_data_body body env self]
    | product fields | sum fields =>
      simp only [openDataBody, Ty.interp, RecursiveBody.mapLifetime, RecursiveBody.interp,
        interp_open_data_fields fields env self]

  private theorem interp_open_data_fields (fields : List (RecursiveBody (LftTerm Γ)))
      (env : Env GF Γ) (self : TypeMeaning GF) :
      ((openDataFields fields).interp (env.extend (s := .type) self)).toList.map (·.ty) =
        RecursiveBody.interpList self.ty (RecursiveBody.mapLifetimes env.resolveLft fields) := by
    cases fields with
    | nil => rfl
    | cons head rest =>
      simp only [openDataFields, Types.interp, Vector.toList_cast, Vector.toList_append, List.map_append,
        RecursiveBody.mapLifetimes, RecursiveBody.interpList]
      change (((openDataBody head).interp (env.extend (s := .type) self)).ty ::
        ((openDataFields rest).interp (env.extend (s := .type) self)).toList.map (·.ty)) = _
      rw [interp_open_data_body head env self, interp_open_data_fields rest env self]
end

mutual
  private theorem interp_open_body (body : ParametricRecursiveBody (LftTerm Γ) n) (parameters : Types Γ n)
      (env : Env GF Γ) (self : TypeMeaning GF) :
      ((openRecursiveBody parameters body).interp (env.extend (s := .type) self)).ty =
        ParametricRecursiveBody.interp (fun i => ((parameters.interp env).get i).ty) self.ty
          (body.mapLifetime env.resolveLft) := by
    cases body with
    | data body => exact interp_open_data_body body env self
    | parameter slot =>
      exact congrArg TypeMeaning.ty
        ((Ty.interp_weaken (b := .type) (parameters.get slot) env self).trans
          (Types.get_interp parameters env slot).symm)
    | owned allocation body =>
      simp only [openRecursiveBody, Ty.interp, ParametricRecursiveBody.mapLifetime, ParametricRecursiveBody.interp,
        interp_open_body body parameters env self]
    | unique κ body | shared κ body =>
      simp only [openRecursiveBody, Ty.interp, TypeMeaning.borrowed, ParametricRecursiveBody.mapLifetime,
        ParametricRecursiveBody.interp, resolve_weaken env self κ, interp_open_body body parameters env self]
    | product fields | sum fields =>
      simp only [openRecursiveBody, Ty.interp, ParametricRecursiveBody.mapLifetime, ParametricRecursiveBody.interp,
        interp_open_fields fields parameters env self]

  private theorem interp_open_fields (fields : List (ParametricRecursiveBody (LftTerm Γ) n))
      (parameters : Types Γ n) (env : Env GF Γ) (self : TypeMeaning GF) :
      ((openRecursiveFields parameters fields).interp (env.extend (s := .type) self)).toList.map (·.ty) =
        ParametricRecursiveBody.interpList (fun i => ((parameters.interp env).get i).ty) self.ty
          (ParametricRecursiveBody.mapLifetimes env.resolveLft fields) := by
    cases fields with
    | nil => rfl
    | cons head rest =>
      simp only [openRecursiveFields, Types.interp, Vector.toList_cast, Vector.toList_append, List.map_append,
        ParametricRecursiveBody.mapLifetimes, ParametricRecursiveBody.interpList]
      change (((openRecursiveBody parameters head).interp (env.extend (s := .type) self)).ty ::
        ((openRecursiveFields parameters rest).interp (env.extend (s := .type) self)).toList.map (·.ty)) = _
      rw [interp_open_body head parameters env self, interp_open_fields rest parameters env self]
end

theorem interp_open_recursive_body (body : ParametricRecursiveBody (LftTerm Γ) n) (parameters : Types Γ n)
    (env : Env GF Γ) (self : TypeMeaning GF) :
    ((openRecursiveBody parameters body).interp (env.extend (s := .type) self)).ty =
      (recursiveBodyAt body parameters (env.extend (s := .type) self)).ty :=
  interp_open_body body parameters env self


end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
