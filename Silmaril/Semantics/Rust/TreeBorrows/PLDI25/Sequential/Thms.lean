module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Sequential.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Range.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Sequential

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25

/-- Distinct binders exchange substitutions of closed results (`subst_val_twice_exchange`). -/
theorem Expr.subst_commutes {V P : Type} (x y : String) (a b : Result V P)
    (distinct : x ≠ y) (e : Expr V P) :
    (e.subst x a).subst y b = (e.subst y b).subst x a :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.subst_commutes x y a b distinct e

/-- Exact four-step inversion and construction for the addressed prefix.
Successful traces reach the twice-substituted continuation and the two-copy
state. A fault at either copy prevents a four-step trace. -/
theorem adjacentReads_four_steps_iff (other : StepRelation) (x y : String) (a b : Place)
    (body last : Expr) (state final : AddressedState) (distinct : x ≠ y) :
    Steps (Step other) 4 (adjacentReads x y a b body) state last final ↔
      ∃ va next vb, state.copy a = some (va, next) ∧ next.copy b = some (vb, final) ∧
        (body.subst x (.val va)).subst y (.val vb) = last :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.adjacentReads_four_steps_iff
    other x y a b body last state final distinct

/-- On a well-formed addressed state, either order reaches the continuation exactly
when both copies are individually admissible in the initial state. If either
initial copy faults, both four-step endpoint sets are empty. -/
theorem adjacentReads_can_finish_iff (other : StepRelation) (x y : String) (a b : Place)
    (body : Expr) (state : AddressedState) (distinct : x ≠ y) (wf : state.ReadWellFormed) :
    (∃ last final, Steps (Step other) 4 (adjacentReads x y a b body) state last final) ↔
      state.copy a ≠ none ∧ state.copy b ≠ none :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.adjacentReads_can_finish_iff
    other x y a b body state distinct wf

/-- The witness is four primitive reductions: copy, bind, copy, bind. For any
addressed state satisfying `ReadWellFormed`, neither order can terminate before
four steps, and each has the same set of expression-state pairs at step four.
This also covers stuck prefixes, without assuming either copy is admissible. -/
theorem read_reorder_four (other : StepRelation) (x y : String) (a b : Place) (body : Expr)
    (distinct : x ≠ y) :
    EventuallyEqualAt (Step other) (adjacentReads x y a b body) (adjacentReads y x b a body) 4 :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.read_reorder_four other x y a b body distinct

/-- The archive's `read_reorder.v:read_reorder` at the sequential copy/bind boundary,
for arbitrary continuations of the model. -/
theorem read_reorder (other : StepRelation) (x y : String) (a b : Place) (body : Expr)
    (distinct : x ≠ y) :
    EventuallyEqual (Step other) (adjacentReads x y a b body) (adjacentReads y x b a body) :=
  ⟨4, read_reorder_four other x y a b body distinct⟩

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25
