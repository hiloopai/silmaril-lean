module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Recursive.Subtype.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Aggregate.Subtype.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.LifetimeInclusion.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Recursive.Monotone.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.OwnedPointer.Inclusion.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.UniqueRef.Variance.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort

open Silmaril.Semantics.Rust.RustBelt.CPS.Typing
open Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
open Iris Packed OwnedDerivation
open RecursiveBody (Polarity)

variable {GF : BundledGFunctors} [TypeG GF]
variable {Γ : List VarSort} {n m : Nat}
variable {E : Edges Γ} {L : LocalLifetimes Γ}

theorem types_get_interp (types : Types Γ n) (env : Env GF Γ) (i : Fin n) :
    (types.interp env).get i = (types.get i).interp env := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases types with
    | cons head tail =>
      refine Fin.cases ?_ (fun j => ?_) i
      · change ((Types.cons head tail).interp env)[0] = _
        simp only [Types.get, Types.interp, Fin.cases_zero, Vector.getElem_cast]
        rw [Vector.getElem_append_left (by decide : 0 < 1)]
        rfl
      · change ((Types.cons head tail).interp env)[j.val + 1] = _
        simp only [Types.get, Types.interp, Fin.cases_succ, Vector.getElem_cast]
        rw [Vector.getElem_append_right _ (Nat.succ_le_succ (Nat.zero_le _))]
        exact ih tail j

theorem lifetime_incl_subst {Δ : List VarSort} {short long : LftTerm Γ} (witness : LifetimeIncl E L short long)
    (σ : Substitution Γ Δ) :
    LifetimeIncl (E.replace σ) (L.replace σ) (short.replace σ) (long.replace σ) := by
  induction witness with
  | refl κ => exact .refl (κ.replace σ)
  | localParent entry parent =>
    exact .localParent (List.mem_map.mpr ⟨_, entry, rfl⟩) (List.mem_map.mpr ⟨_, parent, rfl⟩)
  | externalEdge edge => exact .externalEdge (List.mem_map.mpr ⟨_, edge, rfl⟩)
  | trans _ _ first second => exact .trans first second

private theorem lifetime_incl_resolve {short long : LftTerm Γ}
    (incl : LifetimeIncl E L short long) (env : Env GF Γ) :
    LifetimeInclusion (L.interp env) (E.interp env) (env.resolveLft short) (env.resolveLft long) := by
  induction incl with
  | refl κ => exact .refl (env.resolveLft κ)
  | localParent entry parent =>
    exact .localParent (List.mem_map.mpr ⟨_, entry, rfl⟩) (List.mem_map.mpr ⟨_, parent, rfl⟩)
  | externalEdge edge => exact .externalEdge (List.mem_map.mpr ⟨_, edge, rfl⟩)
  | trans _ _ first second => exact .trans first second

theorem lifetime_incl_interp (env : Env GF Γ) {short long : LftTerm Γ}
    (incl : LifetimeIncl E L short long) :
    Borrow.LocalLifetimeIncl (GF := GF) (E.interp env) (L.interp env)
      (env.resolveLft short) (env.resolveLft long) :=
  lifetime_inclusion_interp (E.interp env) (fun _ h => h) (lifetime_incl_resolve incl env)

theorem recursive_body_subtype_interp (env : Env GF Γ) {left : Types Γ n} {right : Types Γ m}
    {p : Polarity} {a : ParametricRecursiveBody (LftTerm Γ) n} {b : ParametricRecursiveBody (LftTerm Γ) m}
    (witness : RecursiveBodySubtype E L left right p a b) {x y : TypeMeaning GF}
    (self : subtype (E.interp env) (L.interp env) x.ty y.ty) :
    subtype (E.interp env) (L.interp env)
      (recursiveBodyAt a left (env.extend (s := .type) (p.left x y))).ty
      (recursiveBodyAt b right (env.extend (s := .type) (p.right x y))).ty := by
  let external := E.interp env
  let locals := L.interp env
  let params {k : Nat} (types : Types Γ k) := fun i => ((types.interp env).get i).ty
  refine RecursiveBodySubtype.rec
    (motive_1 := fun left right p a b _ => subtype external locals
      (ParametricRecursiveBody.interp (params left) (p.left x y).ty (a.mapLifetime env.resolveLft))
      (ParametricRecursiveBody.interp (params right) (p.right x y).ty (b.mapLifetime env.resolveLft)))
    (motive_2 := fun left right p a b _ => List.Forall₂ (subtype external locals)
      (ParametricRecursiveBody.interpList (params left) (p.left x y).ty
        (ParametricRecursiveBody.mapLifetimes env.resolveLft a))
      (ParametricRecursiveBody.interpList (params right) (p.right x y).ty
        (ParametricRecursiveBody.mapLifetimes env.resolveLft b)))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ witness
  · intros
    exact self
  · intro _ _ _ _ _ i j same
    change subtype external locals (params _ i) (params _ j)
    simp only [params, types_get_interp, same]
    exact subtype_refl external locals _
  · intros
    exact subtype_refl external locals _
  · intros
    exact subtype_refl external locals _
  · intros
    exact subtype_refl external locals _
  · intro _ _ _ _ _ _ _ allocation _ pointee
    exact Shared.OwnedPointer.own_mono external locals allocation _ _ pointee
  · intro _ _ _ _ _ _ _ _ _ edge _ pointee
    exact Packed.shr_mono external locals _ _ _ _ (lifetime_incl_interp env edge) pointee
  · intro _ _ _ _ p _ _ _ _ edge _ _ forward backward
    exact Shared.UniqueRef.uniq_mono external locals _ _ _ _
      (lifetime_incl_interp env edge) ⟨forward, by
        simpa only [Polarity.left_flip, Polarity.right_flip] using backward⟩
  · intro _ _ _ _ _ _ _ _ fields
    exact product_mono' external locals _ _ fields
  · intro _ _ _ _ _ _ _ _ variants
    exact sum_mono' external locals _ _ variants
  · intros
    exact .nil
  · intro _ _ _ _ _ _ _ _ _ _ _ head tail
    exact .cons head tail

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
