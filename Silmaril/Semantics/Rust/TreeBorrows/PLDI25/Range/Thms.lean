module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Range.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Range

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25

/-- Both range orders return the same forest or both fail. This includes overlapping
ranges and disjoint ranges in the same or different blocks. -/
theorem Forest.read_commutes (forest : Forest) (calls : List CallId) (a b : Place) :
    (forest.read calls a).bind (fun next => next.read calls b) =
      (forest.read calls b).bind (fun next => next.read calls a) :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.forest_read_commutes forest calls a b

/-- A successful range read preserves admissibility of every other range read. -/
theorem Forest.read_failure_iff (forest next : Forest) (calls : List CallId) (a b : Place)
    (wf : forest.ReadWellFormed) (readA : forest.read calls a = some next) :
    next.read calls b = none ↔ forest.read calls b = none :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.forest_read_failure_iff forest next calls a b wf readA

/-- A successful copy preserves whether any other copy faults, including a missing heap
cell or an absent block or tag. -/
theorem AddressedState.copy_failure_iff (state : AddressedState) (a b : Place) (value : Value)
    (next : AddressedState) (wf : state.forest.ReadWellFormed) (readA : state.copy a = some (value, next)) :
    next.copy b = none ↔ state.copy b = none :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.copy_failure_iff state a b value next wf readA

/-- Two copies either return the same actual values for each place and the same final
state or both orders fault. No initial admissibility premise is needed. -/
theorem AddressedState.copy_commutes (state : AddressedState) (a b : Place) :
    (do
      let (va, next) ← state.copy a
      let (vb, last) ← next.copy b
      pure (va, vb, last) : Option (Value × Value × AddressedState)) =
    (do
      let (vb, next) ← state.copy b
      let (va, last) ← next.copy a
      pure (va, vb, last)) :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.copy_commutes state a b

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25
