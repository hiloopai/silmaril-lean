module

public import Silmaril.SSA.IndexedKrishnaswami.Program
public import Silmaril.SSA.IndexedKrishnaswami.Blocks
public import Silmaril.SSA.CalculusInstitution.Provability
public import Silmaril.SSA.CalculusInstitution.EnrichedValidity

/-!
# Translation validation for Neel Krishnaswami's indexed calculi

The small categorical term model detects validity for impure expressions,
labels, lexical regions and whole ordinary programs. Imported equations
must be checked after inlining their link. The EEC† results give soundness
for the source's syntactic purity criterion on uniformity.
-/

@[expose] public section

namespace SSA.Indexed

open CategoryTheory Silmaril.SSA.CalculusInstitution Silmaril.SSA.IndexedProducts

variable {d : Dialect} {S : Signature d} {L : Language.{1,0,0} Sig}

/-- Decode a quotient sentence without discarding its source or its link. -/
def decode (P : TermPresentation L) (p : Sentence P.language (Profile.expand S)) :
    Sentence L (Profile.expand S) :=
  p.translate (fun X => P.equations X)

theorem iter_valid_iff (p : Sentence (expressions d .imp).language (Profile.expand S)) :
    (∀ M, ((institution d (expressions d .imp) (Freyd.iter.{0,0,0} .imp).categorical).obj S).Sat M p) ↔
    Eqv (Freyd.inlineIter (decode (expressions d .imp) p)).lhs
      (Freyd.inlineIter (decode (expressions d .imp) p)).rhs :=
  Freyd.iter_linked_iff (decode (expressions d .imp) p)

theorem lab_valid_iff (p : Sentence (controls d).language (Profile.expand S)) :
    (∀ M, ((institution d (controls d) Freyd.lab.{0,0,0}.categorical).obj S).Sat M p) ↔
    LEqv (Freyd.inlineLab (decode (controls d) p)).lhs (Freyd.inlineLab (decode (controls d) p)).rhs :=
  Freyd.lab_linked_iff (decode (controls d) p)

theorem tree_valid_iff (p : Sentence (trees d).language (Profile.expand S)) :
    (∀ M, ((institution d (trees d) Freyd.lexical.{0,0,0}.categorical).obj S).Sat M p) ↔
    LEqv (Freyd.inlineRegion (decode (trees d) p)).lhs (Freyd.inlineRegion (decode (trees d) p)).rhs :=
  Freyd.lexical_linked_iff (decode (trees d) p)

theorem flat_valid_iff (p : Sentence (programs d).language (Profile.expand S)) :
    (∀ M, ((institution d (programs d) Freyd.program.{0,0,0}.categorical).obj S).Sat M p) ↔
    LEqv (Freyd.inlineProgram (decode (programs d) p)).lhs
      (Freyd.inlineProgram (decode (programs d) p)).rhs :=
  Freyd.ordinary_linked_iff (decode (programs d) p)

universe v u i
variable {H : Type i} (b : H → Enriched.Model.{v,u})

theorem val_sound (p : Sentence (values d).language (Profile.expand S))
    (h : SSA.EEC.VEq SSA.EEC.Side.pure
      (decode (values d) p).equation.lhs (decode (values d) p).equation.rhs) :
    ∀ M, ((institution d (values d) (Enriched.val b)).obj S).Sat M p :=
  Enriched.value_sound b p.link _ h

theorem cmp_sound (p : Sentence (computations d).language (Profile.expand S))
    (h : SSA.EEC.CEq SSA.EEC.Side.pure
      (decode (computations d) p).equation.lhs (decode (computations d) p).equation.rhs) :
    ∀ M, ((institution d (computations d) (Enriched.cmp b)).obj S).Sat M p :=
  Enriched.computation_sound b p.link _ h

end SSA.Indexed
