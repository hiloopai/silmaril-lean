module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.CallClient.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivationCallClient

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation

open Iris.ProgramLogic

/-- The ordinary CPS call transfers the owned input, then hands the result
and the disjoint caller allocation to its installed continuation. -/
theorem ordinary_call_derived : MainDerivation "return" ordinaryCallBody :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.ordinary_call_derived

theorem ordinary_call_adequate :
    adequate .NotStuck (entry (mainValue ordinary_call_derived)) Heap.empty (fun _ _ => True) :=
  main_adequate ordinary_call_derived

/-- The callee reads a boxed unique argument. The caller recovers its
original owner at lifetime end and frees it with the separate frame. -/
theorem borrowed_call_derived : MainDerivation "return" borrowedCallBody :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.borrowed_call_derived

theorem borrowed_call_adequate :
    adequate .NotStuck (entry (mainValue borrowed_call_derived)) Heap.empty (fun _ _ => True) :=
  main_adequate borrowed_call_derived

/-- The callee returns the same unique view in a new wrapper. The caller
reads it at its original lifetime and recovers the blocked owner at lifetime end. -/
theorem returned_borrow_derived : MainDerivation "return" returnedBorrowBody :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.returned_borrow_derived

theorem returned_borrow_adequate :
    adequate .NotStuck (entry (mainValue returned_borrow_derived)) Heap.empty (fun _ _ => True) :=
  main_adequate returned_borrow_derived

/-- The second lifetime contains an extra atom relative to its parent. -/
theorem caller_instantiations_distinct (left : Lifetime.Lft) (atom : Lifetime.AtomicLft) :
    left ≠ lifetimeWithParents [left] atom :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.caller_instantiations_distinct left atom

/-- The two calls use the same value at distinct lifetime instantiations. -/
theorem lifetime_instantiation_derived : MainDerivation "return" lifetimeInstantiationBody :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.lifetime_instantiation_derived

theorem lifetime_instantiation_adequate :
    adequate .NotStuck (entry (mainValue lifetime_instantiation_derived)) Heap.empty (fun _ _ => True) :=
  main_adequate lifetime_instantiation_derived

/-- The two-input call returns the box at its declared lifetime index. -/
theorem indexed_borrow_call_derived : MainDerivation "return" indexedBorrowCallBody :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.indexed_borrow_call_derived

theorem indexed_borrow_call_adequate :
    adequate .NotStuck (entry (mainValue indexed_borrow_call_derived)) Heap.empty (fun _ _ => True) :=
  main_adequate indexed_borrow_call_derived

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation
