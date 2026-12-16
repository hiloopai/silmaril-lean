module

public import Silmaril.SSA.IndexedKrishnaswami.Nesting
public import Silmaril.SSA.FreydInstitution.Terms

/-!
# Nest before or after changing dialect

Use Neel Krishnaswami's ordinary and lexical SSA modulo inherited
λ_lab equality. The two paths agree on linked equations and on model
reducts, including the signature coherence for a change of dialect.
-/

public section

namespace Silmaril.SSA.InstitutionAtlas

open CategoryTheory _root_.SSA.Indexed
open Silmaril.SSA.CalculusInstitution

universe i w v u

/-- This square commutes as natural isomorphisms of the room functors.
The target spelling need not be the source spelling. -/
theorem nest_change (d e : Dialect) {H : Type i} (K : H → World.{w,v,u}) :
    Provable.nestingIso d K ≪≫
      changeDialect d (Provable.trees d) (Provable.fragment.inFamily K) e (Provable.trees e) =
    changeDialect d (Provable.programs d) (Provable.fragment.inFamily K) e (Provable.programs e) ≪≫
      Functor.isoWhiskerLeft ((signatureEquivalence d).trans (signatureEquivalence e).symm).functor
        (Provable.nestingIso e K) := by
  unfold Provable.nestingIso changeDialect quotationIso IndexedProducts.reverseIso
  ext X : 3
  simp [expansion]

open _root_.SSA FreydInstitution

/-- Check two graphs in the same local vocabulary. On one side, link
before translating λ_lab to λ_iter. On the other, link the encoded
computation. The exit record determines the common result type. -/
theorem link_graph {S T : Sig} {Γ J : Ctx S} {d e : Dialect}
    (f : SigMap S T) (g : Flat d S Γ J) (h : Flat e S Γ J)
    (cert : Provable.graph g = Provable.graph h) :
    Eqv (f.ltm g.region.expand.tr).D (mapCode f (lty J) .reg h.region.expand.tr.D) := by
  have same : Rgn.Eqv g.region.expand h.region.expand := Quotient.exact cert
  exact (D_natural f _).trans (mapCode_congr f (LEqv.iff_D.mp same))

end Silmaril.SSA.InstitutionAtlas
