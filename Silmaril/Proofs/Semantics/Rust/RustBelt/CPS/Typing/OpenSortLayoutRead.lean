module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Read.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Aggregate.Copy.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.Memcpy.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.BoxAccess.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Traits.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.SumCase.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.OpenSort
open Iris Iris.BI Packed

variable {Γ : List VarSort}
variable {GF : BundledGFunctors} [TypeG GF]
variable {A : TraitContext Γ} {E : Edges Γ} {L : LocalLifetimes Γ} {ty : Ty Γ}
local bi (IProp GF)

theorem layout_read_access (read : LayoutRead A E L ty) (env : Env GF Γ) (available : A.Satisfied env) :
    ∃ input output : Ownership GF,
      (∀ path, (read.input path).interp env = .hasty (path.interp env) input) ∧
      (∀ path, (read.output path).interp env = .hasty (path.interp env) output) ∧
      (⊢ typedRead (E.interp env) (L.interp env) input (ty.interp env).ty.own output) := by
  let pointee := (ty.interp env).ty
  cases read with
  | ownMove allocation =>
    exact ⟨_, _, fun _ => rfl, fun _ => rfl,
      read_own_move _ _ (allocation.interp env) pointee.size pointee.own (Packed.owned_size pointee)⟩
  | ownCopy allocation copy =>
    exact ⟨_, _, fun _ => rfl, fun _ => rfl,
      read_own_copy _ _ (allocation.interp env) pointee.size pointee.own (copy.sound env available).own_copy⟩
  | uniqueCopy κ copy alive =>
    exact ⟨_, _, fun _ => rfl, fun _ => rfl,
      read_uniq _ _ (env.resolveLft κ) pointee.own (copy.sound env available).own_copy (alive.interp env)⟩
  | sharedCopy κ copy alive =>
    exact ⟨_, _, fun _ => rfl, fun _ => rfl,
      read_shr _ _ (env.resolveLft κ) pointee (copy.sound env available) (alive.interp env)⟩

theorem one_cell_interp (width : OneCell ty) (env : Env GF Γ) : (ty.interp env).ty.size = 1 := by
  cases width <;> rfl

theorem layout_deref_at (read : LayoutRead A E L ty) (path : LayoutPath Γ) (env : Env GF Γ)
    (available : A.Satisfied env) (width : (ty.interp env).ty.size = 1) :
    ⊢ (read.instruction path).at env := by
  obtain ⟨input, output, inputAt, outputAt, access⟩ := layout_read_access read env available
  let pointee := (ty.interp env).ty
  have sized : OwnershipHasSize pointee.own 1 := width ▸ (Packed.owned_size pointee)
  have returned (result : Value) :
      (read.instruction path).output.interp (env.extend (s := .val) result) =
        [TypeCtxEntry.hasty (path.interp env) output, TypeCtxEntry.hasty result.toExpr pointee.own] := by
    simp only [LayoutRead.instruction, LayoutResources.interp, List.map_cons, List.map_nil,
      LayoutResource.interp_subst, Substitution.environment_weakenVal, outputAt]
    change [TypeCtxEntry.hasty (path.interp env) output,
      TypeCtxEntry.hasty result.toExpr
        ((ty.subst Substitution.weakenVal).interp (env.extend (s := .val) result)).ty.own] = _
    rw [Ty.interp_subst, Substitution.environment_weakenVal]
  change ⊢ typedInstruction (E.interp env) (L.interp env)
    [(read.input path).interp env] (.read .na1 (path.interp env))
    (fun result => (read.instruction path).output.interp (env.extend (s := .val) result))
  simp only [inputAt, returned]
  exact OwnedDerivation.type_deref_one_instr _ _ input pointee.own output sized access (path.interp env)

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
