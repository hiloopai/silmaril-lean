module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Call.Example.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Call.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSortLayoutCallExample

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LayoutCallExample

open Iris Iris.BI Packed
open Borrow

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

/-- Both discovered occurrences of the child lifetime contribute an
edge at the guarded self occurrence on the second pass. -/
theorem payload_requirements :
    payload.callRequirements slots = some ⟨[lifetime, lifetime],
      [(lifetime, parent), (lifetime, lifetime), (lifetime, lifetime)]⟩ :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LayoutCallExample.payload_requirements

/-- The generated call-to-parent edge follows from lending the child
and using the caller's child-to-parent external edge. -/
theorem external_certificate : signature.ExternalCertificate selection external locals [lifetime] slots :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LayoutCallExample.external_certificate

theorem concrete_compatible (width : Nat) : slots.Compatible (instantiateType width) SlotRequirements.empty :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LayoutCallExample.concrete_compatible width

/-- Substituting a concrete outer parameter gives an ordinary certificate in the
scope with the type slot removed. -/
theorem concrete_certificate (width : Nat) :
    let σ : Substitution Scope Ambient := instantiateType width
    (signature.subst σ).ExternalCertificate (selection.map (Atom.replace σ))
      (external.replace σ) (locals.replace σ) ([lifetime].map (Atom.replace σ)) :=
  external_certificate.subst_of_slots (instantiateType width) (concrete_compatible width)

theorem program_valid (env : Env GF Scope) (valid : slots.Valid env) : ⊢ program.at env :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LayoutCallExample.program_valid env valid

theorem checked_at_width (env : Env GF Ambient) (n : Nat) : ⊢ program.at (atWidth env n) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LayoutCallExample.checked_at_width env n

theorem checked_at_two_widths (env : Env GF Ambient) :
    (⊢ program.at (atWidth env 2)) ∧ (⊢ program.at (atWidth env 5)) :=
  ⟨checked_at_width env 2, checked_at_width env 5⟩

theorem field_offsets (env : Env GF Ambient) :
    fieldOffset (atWidth env 2) = 2 ∧ fieldOffset (atWidth env 5) = 5 :=
  ⟨rfl, rfl⟩

theorem payload_widths (env : Env GF Ambient) :
    (payload.interp (atWidth env 2)).ty.size = 3 ∧ (payload.interp (atWidth env 5)).ty.size = 6 := by
  unfold payload
  rw [Ty.recursiveOpen_width, Ty.recursiveOpen_width]
  exact ⟨rfl, rfl⟩

/-- The actual return box is followed by the residual caller context,
including the unrelated owner blocked at the caller's lifetime. -/
theorem continuation_post (env : Env GF Scope) (result : Value) :
    (receiver.interp env).inputs #v[result] =
      .hasty result.toExpr (Typing.packedBox (payload.interp env).ty) :: callFrame.interp env :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LayoutCallExample.continuation_post env result

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LayoutCallExample
