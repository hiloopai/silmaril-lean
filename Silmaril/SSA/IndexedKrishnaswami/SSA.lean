module

public import Silmaril.SSA.IndexedKrishnaswami.Nesting
public import Silmaril.SSA.IndexedKrishnaswami.Validation
public import Silmaril.SSA.IndexedKrishnaswami.RegionElimination

/-!
# Indexed lexical regions and ordinary SSA programs

The exact-expansion comparison and the coarser nesting comparison are
different institutions. See `docs/projects/compilers/ssa-indexed-regions.md`.
-/

public section

namespace SSA.Indexed

open Silmaril.SSA.CalculusInstitution
variable {d : Dialect} {S : Sig} {Γ L : Ctx S}

/-- The coarser graph quotient coincides with equality in all small
categorical interpretations at the original signature. -/
theorem Provable.graph_eq_valid_iff (p q : Flat d S Γ L) :
    Provable.graph p = Provable.graph q ↔
      ∀ M, (Freyd.program.{0,0,0}.categorical.room S).Sat M
        (Equation.native ⟨(Γ, L), p.expand, q.expand⟩) :=
  (Provable.graph_eq_iff p q).trans
    (Freyd.lexical_valid_iff (programToRegion.equation S ⟨(Γ, L), p.expand, q.expand⟩)).symm

end SSA.Indexed
