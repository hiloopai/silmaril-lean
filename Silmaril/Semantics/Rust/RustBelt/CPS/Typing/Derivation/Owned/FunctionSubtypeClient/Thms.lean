module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.FunctionSubtypeClient.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivationFunctionSubtypeClient

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.FunctionSubtypeClient

open Iris.ProgramLogic Lifetime

theorem distinct_variance (L : LocalCtx) (root : Lft) : FunctionSubtype L [] (source root) (target root) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.FunctionSubtypeClient.distinct_variance L root

theorem nested_fp_wf (selected fixed call : Lft) :
    ((FunctionScheme.forLifetimes (nestedBorrowSignature fixed)).instantiate #v[selected]).external call =
      [(selected, fixed), (call, selected), (selected, fixed), (call, selected)] := by
  rw [instantiated_external]
  simp [nestedBorrowSignature, SignatureType.requirements, LifetimeRef.resolve]

theorem derived : MainDerivation "return" body :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.FunctionSubtypeClient.derived

theorem adequate_main : adequate .NotStuck (entry (mainValue derived)) Heap.empty (fun _ _ => True) :=
  main_adequate derived

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.FunctionSubtypeClient
