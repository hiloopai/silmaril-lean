module

import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Source.Thms

namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Source

private def empty : Sparse.State :=
  ⟨fun _ => none, fun _ => none, [], 0, 0⟩

private def absent : Sparse.Place := ⟨(8, -1), 99, 0⟩

-- The fourth step exposes the continuation without stepping inside it or spawning a thread.
example (body : Expr) :
    Steps HeadEnvelope 4 (adjacentReads "a" "b" absent absent (.fork body)) empty
      (((.fork body : Expr).subst "a" (.val [])).subst "b" (.val [])) empty := by
  apply (adjacentReads_four_steps_iff .envelope _ _ _ _ _ _ _ _ (by decide)).mpr
  exact ⟨[], empty, [], rfl, rfl, rfl⟩

-- Literal Copy itself cannot spawn, even in the upper bound for primitive steps.
example (e : Expr) (next : Sparse.State) :
    ¬ PrimStep HeadEnvelope (.copy (.place absent)) empty e next [.val []] := by
  intro step
  obtain ⟨_, _, _, impossible⟩ := (prim_step_copy_iff .envelope _ _ _ _ _).mp step
  cases impossible

-- With a non-result RHS the Let rule passes through the step's spawn list.
example (body : Expr) :
    PrimStep HeadEnvelope (.letE none (.fork body) (.val [])) empty
      (.letE none (.val [.poison]) (.val [])) empty [body] := by
  exact (prim_step_let_iff .envelope _ _ _ _ _ _ _).mpr
    (Or.inr ⟨_, rfl, ⟨[], _, _, rfl, rfl, Or.inr (.fork body)⟩, rfl⟩)

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Source
