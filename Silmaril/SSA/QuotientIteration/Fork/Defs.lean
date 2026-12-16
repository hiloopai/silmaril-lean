module

public import Silmaril.SSA.QuotientIteration.Thms
public import Silmaril.SSA.PoolBisimCounter.Thms

/-! # A two-round obstruction to unrestricted descent -/

@[expose] public section

namespace Silmaril.SSA.QuotientIteration.Fork

open _root_.SSA Nom PoolBisim PoolBisimCounter
open scoped PoolBisimCounter

abbrev M := machine .block
abbrev Code (X : Type) [Nominal ℤ X] := FsTree ℤ (thrSigF ℤ Unit sig) X
abbrev Class (X : Type) [Nominal ℤ X] := PoolClass M sem X

/-- One parent changes its private natural-number resource before blocking.
The other blocks immediately. -/
noncomputable def inc : Code Unit := ⟨growing, (parents_bisim .block).unfold.fs⟩
noncomputable def stay : Code Unit := ⟨waiting, (parents_bisim .block).unfold.fs'⟩

/-- The parent returns immediately. The child's check can depend on the
parent's part. The child never returns. -/
noncomputable def start : Code Unit := Tree.fs ℤ (spawn (Tree.ret ()))

abbrev PC := Unit ⊕ Unit

/-- The left state performs the fork. A parent return leads to the right
state, which runs the given continuation with all its results tagged as exits. -/
noncomputable def body (k : Code Unit) : PC → Code (Unit ⊕ PC) :=
  Sum.elim (fun _ => FsTree.bind start (fun _ => FsTree.ret (.inr (.inr ()))))
    (fun _ => FsTree.bind k (fun x => FsTree.ret (.inl x)))

end Silmaril.SSA.QuotientIteration.Fork
