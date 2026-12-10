module

public import Silmaril.Logic.Lem.Directives.Inline.Transfer
public import Silmaril.Logic.Lem.ToHOL.Thms
public import Silmaril.Logic.Lem.ToIsabelle.Thms
public import Silmaril.Logic.HOL4.FromLem.Family.Thms

/-! # Translation after expanding a batch of checked Lem definitions -/

public section
namespace Silmaril.Logic.Lem.Directives.Inline

variable {F G : Core.Fragment} (defs : Core.Definitions F G)
  (ps : Set (Core.Sentence (F.sum G))) (q : Core.Sentence (F.sum G))

/-- Standard HOL sequents share one induced interpretation across all premises. -/
theorem hol_entails_iff :
    (ToHOL.family.plain.room F).Entails (ToHOL.sentence '' (eliminate defs '' ps))
        (ToHOL.sentence (eliminate defs q)) ↔
      ∀ M : Core.Interpretation F, (∀ p ∈ ps, p.holds (extend defs M)) → q.holds (extend defs M) :=
  (ToHOL.entails_iff _ _).symm.trans (entails_eliminate_iff defs ps q)

/-- Eliminating a batch and adding its named equations give the same
consequence in the coherent family of Isabelle/HOL specializations. -/
theorem isabelle_equations_iff :
    (ToIsabelle.plain.room F).Entails (ToIsabelle.translate '' (eliminate defs '' ps))
        (ToIsabelle.translate (eliminate defs q)) ↔
      (ToIsabelle.plain.room (F.sum G)).Entails
        (ToIsabelle.equations defs ∪ ToIsabelle.translate '' ps) (ToIsabelle.translate q) := by
  refine ((ToIsabelle.entails_iff _ _).symm.trans (entails_eliminate_iff defs ps q)).trans
    (Iff.trans ?_ (ToIsabelle.entails_defined_iff defs ps q).symm)
  exact ⟨fun h U M => h ⟨U, M⟩, fun h M => h M.types M.terms⟩

open HOL4.FromLem

/-- The automatic HOL4 family only allocates slots for retained symbols. -/
theorem hol4_entails_iff (V : HOL4.FromLem.Family.Supply) :
    (HOL4.FromLem.Family.family.plain.room F).Entails
        (HOL4.FromLem.Family.sentence V '' (eliminate defs '' ps))
        (HOL4.FromLem.Family.sentence V (eliminate defs q)) ↔
      ∀ M : Core.Interpretation F, (∀ p ∈ ps, p.holds (extend defs M)) → q.holds (extend defs M) :=
  (HOL4.FromLem.Family.entails_iff V _ _).symm.trans (entails_eliminate_iff defs ps q)

/-- The HOL4 allocator only needs names for the retained fragment.
Kernel hypotheses must be instances of the eliminated source premises. -/
theorem hol4_of_proves {O : HOL4.TypeOps} {B : Library O} {S : HOL4.Signature O}
    {L : Link B F S} (sep : B.Separated) (inj : Function.Injective L.name)
    (P : Parameters B q.params) (H : List (HOL4.Sentence S))
    (hyps : ∀ t ∈ H, t ∈ instances L (eliminate defs '' ps))
    (proof : HOL.Proves HOL.emptyBound (H.map fun t => t.lower.tm)
      (assertion L (eliminate defs q) P.args).lower.tm) :
    ∀ M : Core.Interpretation F, (∀ p ∈ ps, p.holds (extend defs M)) → q.holds (extend defs M) :=
  (entails_eliminate_iff defs ps q).mp
    (entails_of_proves sep inj _ (eliminate defs q) P H hyps proof)

end Silmaril.Logic.Lem.Directives.Inline
