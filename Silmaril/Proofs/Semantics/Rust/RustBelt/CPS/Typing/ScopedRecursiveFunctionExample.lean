module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.ScopedType.Example.Defs

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.ScopedType.Example

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.ScopedType CPS.Typing.ScopedType.Example
open Iris Lifetime Packed
open CPS.Typing.OwnedDerivation (LifetimeRef)

variable {GF : BundledGFunctors} [TypeG GF]

theorem inner_external (outer own call : Lft) :
    scopedFunctionExternal (#v[outer] ++ #v[own]) ⟨[], []⟩ innerArgs (.data .self)
      [(.bound 1, .bound 0)] call = [(own, outer), (call, outer), (call, own)] := by
  simp [scopedFunctionExternal, innerArgs, ScopedArguments.requirements, ScopedType.requirements,
    RecursiveBody.mapLifetime, RecursiveBody.requirements, LifetimeRef.resolve]

theorem inner_uses_both_scopes (outer : Lft) (self : PackedType GF) :
    inner.interp #v[outer] ⟨[], []⟩ self =
      packedFunction (fun localLfts : Vector Lft 1 =>
        let own := localLfts[0]
        ⟨fun call => [(own, outer), (call, outer), (call, own)],
          #v[sharedRef outer self, sharedRef own self], self⟩) := by
  rw [inner, ScopedType.interp]
  apply congrArg (fun fp : Vector Lft 1 → FunctionParams GF 2 => packedFunction fp)
  funext localLfts
  have selected : localLfts = #v[localLfts[0]] := by
    apply Vector.ext
    intro i hi
    have equal : i = 0 := by omega
    subst i
    simp
  rw [show (#v[outer] ++ localLfts) = (#v[outer] ++ #v[localLfts[0]]) from
    congrArg (fun choice => #v[outer] ++ choice) selected]
  have env : scopedFunctionExternal (#v[outer] ++ #v[localLfts[0]]) ⟨[], []⟩ innerArgs (.data .self)
      [(.bound 1, .bound 0)] = fun call =>
        [(localLfts[0], outer), (call, outer), (call, localLfts[0])] :=
    funext (inner_external outer localLfts[0])
  dsimp only
  rw [env]
  simp [innerArgs, ScopedArguments.interp, ScopedType.interp, RecursiveBody.mapLifetime, RecursiveBody.interp,
    LifetimeRef.resolve]

theorem outer_lifetime_changes_inner_environment {a b own call : Lft} (different : a ≠ b) :
    scopedFunctionExternal (#v[a] ++ #v[own]) ⟨[], []⟩ innerArgs (.data .self)
      [(.bound 1, .bound 0)] call ≠
    scopedFunctionExternal (#v[b] ++ #v[own]) ⟨[], []⟩ innerArgs (.data .self)
      [(.bound 1, .bound 0)] call := by
  rw [inner_external, inner_external]
  exact fun equal => different (congrArg Prod.snd (List.cons.inj equal).1)

theorem recursive_callable_shape :
    recursiveCallable (GF := GF) =
      packedFunction (fun outer : Vector Lft 1 =>
        ⟨fun _ => [], #v[inner.interp outer ⟨[], []⟩ recursiveCallable], recursiveCallable⟩) := by
  calc
    recursiveCallable (GF := GF) = (ScopedType.function 1 outerArgs (.data .self) []).interp #v[] ⟨[], []⟩ recursiveCallable :=
      fixedFunction_unfold #v[] 1 outerArgs (.data .self) []
    _ = _ := by
      rw [ScopedType.interp]
      apply congrArg (fun fp : Vector Lft 1 → FunctionParams GF 1 => packedFunction fp)
      funext outer
      dsimp only
      have outerEnv : ((#v[] : Vector Lft 0) ++ outer) = outer := by
        simpa only [Vector.cast_rfl] using (Vector.empty_append (xs := outer))
      rw [outerEnv]
      rfl

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.ScopedType.Example
