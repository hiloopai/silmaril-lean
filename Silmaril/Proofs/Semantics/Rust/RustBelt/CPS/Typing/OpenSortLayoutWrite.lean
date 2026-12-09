module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Write.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Owned.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Unique.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Borrow.Write.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.BoxAccess.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.SumCase.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.OpenSort
open Iris Iris.BI Packed

variable {Γ : List VarSort}
variable {GF : BundledGFunctors} [TypeG GF]
variable {E : Edges Γ} {L : LocalLifetimes Γ} {ty : Ty Γ}
local bi (IProp GF)

private theorem contents_sized (before : LayoutContents Γ) (env : Env GF Γ) :
    OwnershipHasSize (before.interp env).2 (before.interp env).1 := by
  cases before with
  | typed ty => exact Packed.owned_size (ty.interp env).ty
  | uninit width => exact uninit_ownership_has_size (width.interp env)

theorem layout_write_access (access : LayoutWrite E L ty) (env : Env GF Γ)
    (width : access.WidthMatches env) :
    ∃ input output : Ownership GF,
      (∀ dst, (access.input dst).interp env = .hasty (dst.interp env) input) ∧
      (∀ dst, (access.output dst).interp env = .hasty (dst.interp env) output) ∧
      (⊢ typedWrite (E.interp env) (L.interp env) input (ty.interp env).ty.size
        (ty.interp env).ty.own output) := by
  let replacement := (ty.interp env).ty
  cases access with
  | owned n before =>
    change replacement.size = (before.interp env).1 at width
    refine ⟨_, _, fun _ => rfl, fun _ => rfl, ?_⟩
    change ⊢ typedWrite _ _
      (Borrow.ownPtrOwnership (n.interp env) (before.interp env).1 (before.interp env).2)
      replacement.size replacement.own (Borrow.ownPtrOwnership (n.interp env) replacement.size replacement.own)
    rw [width]
    exact Borrow.write_own_sized _ _ (n.interp env) _ _ _ (contents_sized before env)
  | unique κ alive =>
    exact ⟨_, _, fun _ => rfl, fun _ => rfl,
      write_uniq _ _ (env.resolveLft κ) replacement.size replacement.own
        (Packed.owned_size replacement) (alive.interp env)⟩

theorem layout_assign_at (access : LayoutWrite E L ty) (dst rhs : LayoutPath Γ) (env : Env GF Γ)
    (width : access.WidthMatches env) (one : (ty.interp env).ty.size = 1) :
    ⊢ (access.instruction dst rhs).at env := by
  obtain ⟨input, output, inputAt, outputAt, write⟩ := layout_write_access access env width
  have returned (result : Value) :
      (access.instruction dst rhs).output.interp (env.extend (s := .val) result) =
        [TypeCtxEntry.hasty (dst.interp env) output] := by
    simp only [LayoutWrite.instruction, LayoutResources.interp, List.map_cons, List.map_nil,
      LayoutResource.interp_subst, Substitution.environment_weakenVal, outputAt]
  change ⊢ typedInstruction (E.interp env) (L.interp env)
    [(access.input dst).interp env, .hasty (rhs.interp env) (ty.interp env).ty.own]
    (.write .na1 (dst.interp env) (rhs.interp env))
    (fun result => (access.instruction dst rhs).output.interp (env.extend (s := .val) result))
  simp only [inputAt, returned]
  exact OwnedDerivation.type_assign_one_instr _ _ input (ty.interp env).ty.own output
    (one ▸ write) (dst.interp env) (rhs.interp env)

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
