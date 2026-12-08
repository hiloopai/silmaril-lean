module

public import Silmaril.Machine.RegisterFragment.Sim.Defs
import Silmaril.Proofs.Machine.RegisterFragment.Sim

/-!
# Simulations: identities, composition and transport of framed reindexings

* `Sim.refl`, `Sim.comp`, `Sim.mono`: simulations along equality, composition along
  `Relation.Comp` of the instruction and state relations, and weakening of the instruction
  relation.
* `Frag.Hom.sim`, `Frag.Hom.simRev`: a framed reindexing `f : X ⟶ Y` is a simulation of `Y` by
  `X` and of `X` by `Y`, along `f.reindex` and `f.frame.get`, for every relator.
* The relators keep the kinds apart: `Relator.option_none_some` (no successor does not refine a
  successor), `Relator.ub_refines` (everything refines abstract UB), `Relator.ub_not_refines_ok`
  (concrete UB does not refine a result).
-/

@[expose] public section

namespace Silmaril.Machine.RegisterFragment

open CategoryTheory

universe u

variable {M : Type u → Type u} [Functor M] [LawfulFunctor M]

omit [LawfulFunctor M] in
theorem Sim.refl (L : Relator M) (X : Frag M) : Sim L X X Eq Eq :=
  Proofs.Machine.RegisterFragment.Sim.refl L X

omit [LawfulFunctor M] in
/-- Simulations compose, along the composites of the instruction and state relations. -/
theorem Sim.comp {L : Relator M} {C B A : Frag M} {P : C.Inst → B.Inst → Prop}
    {P' : B.Inst → A.Inst → Prop} {R : C.State → B.State → Prop}
    {R' : B.State → A.State → Prop}
    (h : Sim L C B P R) (h' : Sim L B A P' R') :
    Sim L C A (Relation.Comp P P') (Relation.Comp R R') :=
  Proofs.Machine.RegisterFragment.Sim.comp h h'

omit [LawfulFunctor M] in
theorem Sim.mono {L : Relator M} {C A : Frag M} {P P' : C.Inst → A.Inst → Prop}
    {R : C.State → A.State → Prop} (h : Sim L C A P R) (hP : ∀ j i, P' j i → P j i) :
    Sim L C A P' R :=
  Proofs.Machine.RegisterFragment.Sim.mono h hP

/-- A framed reindexing `X ⟶ Y` is a simulation of `Y` by `X`. -/
theorem Frag.Hom.sim (L : Relator M) {X Y : Frag M} (f : X ⟶ Y) :
    Sim L Y X (fun j i => f.reindex j = i) (fun s r => f.frame.get s = r) :=
  Proofs.Machine.RegisterFragment.Sim.hom_sim L f

/-- A framed reindexing `X ⟶ Y` is a simulation of `X` by `Y`. -/
theorem Frag.Hom.simRev (L : Relator M) {X Y : Frag M} (f : X ⟶ Y) :
    Sim L X Y (fun i j => f.reindex j = i) (fun r s => f.frame.get s = r) :=
  Proofs.Machine.RegisterFragment.Sim.hom_simRev L f

/-! ## The relators keep no successor, UB and results apart -/

theorem Relator.option_none_some {α β : Type u} (R : α → β → Prop) (b : β) :
    ¬ Relator.option.rel R none (some b) := fun h => h

theorem Relator.option_some_none {α β : Type u} (R : α → β → Prop) (a : α) :
    ¬ Relator.option.rel R (some a) (none : Option β) := fun h => h

theorem Relator.ub_refines {α β : Type u} (R : α → β → Prop) (x : UB α) :
    Relator.ub.rel R x (.ub : UB β) := by
  cases x <;> trivial

theorem Relator.ub_not_refines_ok {α β : Type u} (R : α → β → Prop) (b : β) :
    ¬ Relator.ub.rel R (.ub : UB α) (.ok b) := fun h => h

end Silmaril.Machine.RegisterFragment
