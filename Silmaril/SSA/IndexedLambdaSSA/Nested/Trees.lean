module

public import Silmaril.SSA.IndexedLambdaSSA.Nested.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Semantics.ITree.Thms

/-! # Whole weak trees for nested indexed λSSA -/

@[expose] public section

namespace Silmaril.SSA.IndexedLambdaSSA.Nested

open Silmaril.Isotope LambdaSSA.Semantics.Interaction
open Silmaril.Elgot.ITree

universe u v w
variable {Φ : Type u} {α : Type v} {F : Type w → Type w}

/-- Calls can be arbitrary weak trees. As in the native interpretation,
an invalid elimination has no visible root. -/
noncomputable def trees (instr : Primitive F Φ α) : Operations Φ α (Tree F) where
  ret := pure
  thenDo := Bind.bind
  stuck := diverge
  call := instr
  graph {b} entry rows :=
    let step := fun p : BlockInput α b => rows p.1 p.2 >>= fun j => pure (splitTransfer b j)
    entry >>= fun j => Sum.elim pure (iterate step) (splitTransfer b j)

end Silmaril.SSA.IndexedLambdaSSA.Nested
