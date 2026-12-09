module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.ScopedCallableClient.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.ScopedType.Example.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivationScopedCallableClient

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.ScopedCallableClient

open Iris Iris.ProgramLogic Lifetime Packed

theorem derived : MainDerivation "return" body :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.ScopedCallableClient.derived

theorem closed_adequate :
    adequate .NotStuck (entry (mainValue derived)) Heap.empty (fun _ _ => True) :=
  main_adequate derived

theorem closed_sound {reached : Config} (reach : Reaches ([entry (mainValue derived)], Heap.empty) reached) :
    NonracingThreadpool reached.1 reached.2 ∧
      ∀ thread ∈ reached.1, PrimStep.NotStuck (thread, reached.2) :=
  main_sound derived reach

/-- Closing the enclosing index under the callback binder leaves its
own bound lifetime selectable and preserves all three external edges. -/
theorem nested_specialization {GF : BundledGFunctors} [TypeG GF] (outer : Lft) (self : PackedType GF) :
    let σ : LifetimeSubstitution 1 0 := fun _ => .fixed outer
    (ScopedType.Example.inner.subst σ).interp #v[] ⟨[], []⟩ self =
      packedFunction (fun localLfts : Vector Lft 1 =>
        let own := localLfts[0]
        ⟨fun call => [(own, outer), (call, outer), (call, own)],
          #v[sharedRef outer self, sharedRef own self], self⟩) :=
  (ScopedType.Example.inner.interp_subst (fun _ => .fixed outer) #v[] ⟨[], []⟩ self).trans
    (ScopedType.Example.inner_uses_both_scopes outer self)

/-- The selected borrow contributes one fresh edge as an input and one
as a result, after the declared edge to the enclosing lifetime. -/
theorem mixed_external (outer selected fresh : Lft) :
    ((SignatureScheme.recursiveCallable (mixedSignature outer)).instantiate #v[selected]).external fresh =
      [(selected, outer), (fresh, selected), (fresh, selected)] :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.ScopedCallableClient.mixed_external outer selected fresh

theorem mixed_derived : MainDerivation "return" mixedBody :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.ScopedCallableClient.mixed_derived

theorem mixed_adequate :
    adequate .NotStuck (entry (mainValue mixed_derived)) Heap.empty (fun _ _ => True) :=
  main_adequate mixed_derived

theorem mixed_sound {reached : Config} (reach : Reaches ([entry (mainValue mixed_derived)], Heap.empty) reached) :
    NonracingThreadpool reached.1 reached.2 ∧
      ∀ thread ∈ reached.1, PrimStep.NotStuck (thread, reached.2) :=
  main_sound mixed_derived reach

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.ScopedCallableClient
