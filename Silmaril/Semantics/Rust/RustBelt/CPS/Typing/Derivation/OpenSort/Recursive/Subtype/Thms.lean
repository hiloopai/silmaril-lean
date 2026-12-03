module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Recursive.Subtype.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSortRecursiveSubtype
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Recursive.Monotone.Thms

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort

open Iris Packed
open RecursiveBody (Polarity)

variable {GF : BundledGFunctors} [TypeG GF]
variable {Γ : List VarSort} {n m : Nat}
variable {E : Edges Γ} {L : LocalLifetimes Γ}

theorem Types.get_interp (types : Types Γ n) (env : Env GF Γ) (i : Fin n) :
    (types.interp env).get i = (types.get i).interp env :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.types_get_interp types env i

theorem LifetimeIncl.interp (env : Env GF Γ) {short long : LftTerm Γ}
    (incl : LifetimeIncl E L short long) :
    Borrow.LocalLifetimeIncl (GF := GF) (E.interp env) (L.interp env)
      (env.resolveLft short) (env.resolveLft long) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.lifetime_incl_interp env incl

theorem LifetimeIncl.subst {Δ : List VarSort} {short long : LftTerm Γ}
    (incl : LifetimeIncl E L short long) (σ : Substitution Γ Δ) :
    LifetimeIncl (E.replace σ) (L.replace σ) (short.replace σ) (long.replace σ) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.lifetime_incl_subst incl σ

/-- [T-rec](https://plv.mpi-sws.org/rustbelt/popl18/appendix.pdf#page=10)
at one ambient valuation. The two body environments extend that same
valuation with independently chosen, directionally related self types.
The subtype premise and conclusion have exactly the same lifetime contexts.
Uses frozen [fixpoint_mono](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/fixpoint.v#L100-115). -/
theorem Ty.recursiveOpen_subtype_at (env : Env GF Γ) (E : Edges Γ) (L : LocalLifetimes Γ)
    {a : ParametricRecursiveBody (LftTerm Γ) n} {b : ParametricRecursiveBody (LftTerm Γ) m}
    (guardA : a.Guarded) (guardB : b.Guarded) (left : Types Γ n) (right : Types Γ m)
    (step : ∀ x y : PackedType GF, subtype (E.interp env) (L.interp env) x y →
      subtype (E.interp env) (L.interp env)
        (recursiveBodyAt a left (env.extend (s := .type) (.withoutRequirements x))).ty
        (recursiveBodyAt b right (env.extend (s := .type) (.withoutRequirements y))).ty) :
    subtype (E.interp env) (L.interp env)
      ((Ty.recursiveOpen a guardA left).interp env).ty ((Ty.recursiveOpen b guardB right).interp env).ty :=
  fixpoint_mono (E.interp env) (L.interp env) _ _
    (recursiveBodyAt_contractive a guardA left env) (recursiveBodyAt_contractive b guardB right env) step

theorem RecursiveBodySubtype.interp (env : Env GF Γ) {left : Types Γ n} {right : Types Γ m}
    {p : Polarity} {a : ParametricRecursiveBody (LftTerm Γ) n} {b : ParametricRecursiveBody (LftTerm Γ) m}
    (witness : RecursiveBodySubtype E L left right p a b) {x y : TypeMeaning GF}
    (self : subtype (E.interp env) (L.interp env) x.ty y.ty) :
    subtype (E.interp env) (L.interp env)
      (recursiveBodyAt a left (env.extend (s := .type) (p.left x y))).ty
      (recursiveBodyAt b right (env.extend (s := .type) (p.right x y))).ty :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.recursive_body_subtype_interp env witness self

/-- An invariant self pointee requires the missing reverse direction. -/
theorem RecursiveBodySubtype.negative_self_rejected {left : Types Γ n} {right : Types Γ m} :
    ¬ RecursiveBodySubtype E L left right .negative .self .self := by
  intro witness
  cases witness

/-- Syntax-directed open T-rec for the represented data constructors,
valid for every valuation of the ambient sorted context. -/
theorem RecursiveBodySubtype.fixed (env : Env GF Γ) {left : Types Γ n} {right : Types Γ m}
    {a : ParametricRecursiveBody (LftTerm Γ) n} {b : ParametricRecursiveBody (LftTerm Γ) m}
    (witness : RecursiveBodySubtype E L left right .positive a b)
    (guardA : a.Guarded) (guardB : b.Guarded) :
    subtype (E.interp env) (L.interp env)
      ((Ty.recursiveOpen a guardA left).interp env).ty ((Ty.recursiveOpen b guardB right).interp env).ty :=
  Ty.recursiveOpen_subtype_at env E L guardA guardB left right (fun _ _ self => witness.interp env self)

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
