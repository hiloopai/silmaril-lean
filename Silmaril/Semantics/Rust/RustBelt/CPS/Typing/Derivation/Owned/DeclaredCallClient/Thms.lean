module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.DeclaredCallClient.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivationDeclaredCallClient

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.DeclaredCallClient

open Iris.ProgramLogic Lifetime

/-- A signature can place fixed lifetimes at either endpoint of a declaration. -/
theorem mixed_declared_external (left right fixed call : Lft) :
    let mixed : FunctionSignature 1 (.indexed 2) :=
      { args := #v[.unique (.bound 1) .unit]
        result := .owned .unit
        declaredOutlives := [(.bound 1, .fixed fixed), (.fixed fixed, .bound 0)] }
    ((FunctionScheme.forLifetimes mixed).instantiate #v[left, right]).external call =
      [(right, fixed), (fixed, left), (call, right)] := by
  simp [SignatureScheme.instantiate, LifetimeRef.resolve, Signature.external,
    SignatureArgument.lifetime, SignatureArgument.mapLifetime]

/-- Swapping the indices requires the reverse edge for this strict
parent-child pair. That edge cannot be derived from the caller's contexts. -/
theorem reversed_call_outlives_rejected (long : Lft) (atom : AtomicLft) :
    let short := lifetimeWithParents [long] atom
    ¬ CallOutlives [(short, [long]), (long, [])] [] (scheme.instantiate #v[short, long]).declaredOutlives :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.DeclaredCallClient.reversed_call_outlives_rejected long atom

/-- The callee derives a reborrow from the declared edge, ends its local
child, and returns the recovered external view. The caller frees both
owners after their lifetimes end and frees its disjoint frame. -/
theorem declared_call_derived : MainDerivation "return" body :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.DeclaredCallClient.declared_call_derived

theorem declared_call_adequate :
    adequate .NotStuck (entry (mainValue declared_call_derived)) Heap.empty (fun _ _ => True) :=
  main_adequate declared_call_derived

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.DeclaredCallClient
