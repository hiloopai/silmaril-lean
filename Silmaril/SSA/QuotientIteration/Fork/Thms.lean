module

public import Silmaril.SSA.QuotientIteration.Fork.Defs
import Silmaril.Proofs.SSA.QuotientIteration.Fork

/-! # No bind or dagger on all pool classes can preserve tree operations -/

public section

namespace Silmaril.SSA.QuotientIteration.Fork

open _root_.SSA Nom PoolBisim PoolBisimCounter
open scoped PoolBisimCounter

/-- The example satisfies the hypotheses of the safe congruence theorems. -/
theorem hyp : Hypotheses M sem :=
  Proofs.hyp

theorem stay_safe : Safe M sem stay :=
  Proofs.stay_safe

theorem inc_safe : Safe M sem inc :=
  Proofs.inc_safe

theorem start_unsafe : ¬ Safe M sem start :=
  Proofs.start_unsafe

/-- At every part, both continuations give the same open-pool observations. -/
theorem parents_eq : toPool M sem inc = toPool M sem stay :=
  Proofs.parents_eq

/-- The unsafe child can detect its parent’s change of resources. -/
theorem bind_gap :
    toPool M sem (FsTree.bind start (fun _ => inc)) ≠ toPool M sem (FsTree.bind start (fun _ => stay)) :=
  Proofs.bind_gap

/-- This counterexample does not meet the stronger local enabling condition. -/
theorem not_localEnabled : ¬ LocalEnabled M := Proofs.not_localEnabled

theorem body_adm (k : Code Unit) : FsTree.Adm (body k) :=
  Proofs.body_adm k

theorem bodies_eq (i : PC) : toPool M sem (body inc i) = toPool M sem (body stay i) :=
  Proofs.bodies_eq i

theorem loop_gap :
    toPool M sem (FsTree.dagger (body inc) (.inl ())) ≠
      toPool M sem (FsTree.dagger (body stay) (.inl ())) :=
  Proofs.loop_gap

/-- Even constant continuations refute a bind on all raw representatives. -/
theorem no_bind :
    ¬ ∃ B : Class Unit → (Unit → Class Unit) → Class Unit,
      ∀ (m : Code Unit) (f : Unit → Code Unit), FsTree.Adm f →
        B (toPool M sem m) (fun x => toPool M sem (f x)) = toPool M sem (FsTree.bind m f) :=
  Proofs.no_bind

/-- Two states suffice to rule out a dagger compatible with all supported bodies. -/
theorem no_dagger :
    ¬ ∃ D : (PC → Class (Unit ⊕ PC)) → PC → Class Unit,
      ∀ f : PC → Code (Unit ⊕ PC), FsTree.Adm f → ∀ i,
        D (fun x => toPool M sem (f x)) i = toPool M sem (FsTree.dagger f i) :=
  Proofs.no_dagger

end Silmaril.SSA.QuotientIteration.Fork
