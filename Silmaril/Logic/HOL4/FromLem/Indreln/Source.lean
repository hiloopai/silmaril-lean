module

public import Silmaril.Logic.HOL4.FromLem.Indreln.Thms
public import Silmaril.Logic.HOL4.FromLem.Mapping.Check
public import Silmaril.Logic.Lem.Indreln.Source.Thms

@[expose] public section

/-! # From Lem's linked relation clauses to HOL4 -/

namespace Silmaril.Logic.HOL4.FromLem.Positive

open Lem Lem.Indreln
open Lem.Indreln.Source (Linked)

variable {E : Source.Environment} {w : Elaboration.World} {s : Elaboration.Scope}
  {rs : List Surface.Relation} {rules : List Surface.Rule} {T : Core.TypeModel}
  (b : Linked E w s rs rules) (V : Family.Vocabulary b.ps.length) (i : Fin rs.length)

/-- Read the generated HOL4 declaration in its canonical expansion.
Existence of a successful witness check characterizes its true tuples. -/
theorem check_iff (M : Core.Model w.frag) (δ : Core.TyEnv b.ps.length)
    (eqs : Generation.EqualArgs T b.sig δ) (xs : Args T b.sig δ i) :
    (∃ v, b.check M eqs i v = some xs) ↔ xs ∈ relations (predicates V b.block M δ) i := by
  rw [exact_relations]; exact b.check_iff M δ eqs i xs

/-- A later clause resolves the canonical relation key to the symbol
whose source interpretation agrees with the new HOL4 constant. -/
theorem linked_value (δ : Core.TyEnv b.ps.length) :
    b.world.lookup (b.key i) = some ⟨_, .inr (Lem.Indreln.Symbol.rel i)⟩ ∧
      @b.world.model T _ (Sum.inr (Lem.Indreln.Symbol.rel i)) δ =
        predicates V b.block (@w.model T) δ i :=
  ⟨b.lookup_rel i, previous V b.block (@w.model T) δ i⟩

open Mapping

/-- An external relation and the private generated predicate are different
constants. Equality of their values at the used instance is exactly the
primitive obligation when the source identity is the linked relation. -/
theorem representation_iff {O : TypeOps} {p : Plan} {B : Library O} {S : HOL4.Signature O}
    (c : Visible p b.world B S ⟨_, predicateTypes b.sig i⟩) (key : c.route.source = b.key i)
    (N : HOL4.Model S) {n : Nat} (args : Fin b.ps.length → Core.Ty n) (σ : Fin n → Ty O 0) :
    let τ := fun j => (ty B (args j)).subst σ
    AgreesAt (link p b.world B S) ((@b.world.model T).reduct (forget p b.world B S)) N σ
      ⟨_, c, args⟩ ↔
        HEq (N.value c.route.target _ c.declared τ)
          (predicates V b.block (@w.model T) (params N.families τ) i) := by
  have id := Option.some.inj (c.resolved.symm.trans (key ▸ b.lookup_rel i))
  have same := eq_of_heq (Sigma.mk.inj id).2
  simp only [AgreesAt, Core.Model.reduct, forget, link, same, (linked_value b V i _).2]

end Silmaril.Logic.HOL4.FromLem.Positive
