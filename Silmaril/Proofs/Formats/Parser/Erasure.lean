module

public import Silmaril.Formats.Parser.Erasure.Defs

public section

namespace Silmaril.Proofs.Formats.Parser.Erasure

open Silmaril.Formats.Parser
open CategoryTheory

universe u

/-- Maps into a canonical span with changing endpoints are determined by their
endpoint functions. -/
theorem total_hom_canonical_ext {X : ParseCSTTotal.{u}} {Y : ParseAST.Obj.{u, u}}
    (f g : X ⟶ ParseCSTTotal.canonical.obj Y) (hs : f.src = g.src) (ha : f.ast = g.ast) :
    f = g := by
  refine ParseCSTTotal.hom_ext hs ha (funext fun c => Subtype.ext (Prod.ext ?_ ?_))
  · exact (f.yield_cst c).trans ((congrFun hs _).trans (g.yield_cst c).symm)
  · exact (f.ast_cst c).trans ((congrFun ha _).trans (g.ast_cst c).symm)

/-- Maps into a canonical span over a fixed carrier are determined by their AST map. -/
theorem over_hom_canonical_ext {S : Type u} {X : ParseCSTOver S}
    {Y : ParseAST.CarrierObj.{u, u} S} (f g : X ⟶ (ParseCSTOver.canonical S).obj Y)
    (ha : f.ast = g.ast) : f = g := by
  refine ParseCSTOver.hom_ext ha (funext fun c => Subtype.ext (Prod.ext ?_ ?_))
  · exact (f.yield_cst c).trans (g.yield_cst c).symm
  · exact (f.ast_cst c).trans ((congrFun ha _).trans (g.ast_cst c).symm)

/-- A witness morphism between canonical spans is sound for the relations. -/
theorem total_sound_of_canonical {X Y : ParseAST.Obj.{u, u}}
    (f : ParseCSTTotal.canonical.obj X ⟶ ParseCSTTotal.canonical.obj Y) :
    ∀ ⦃s a⦄, X.rel s a → Y.rel (f.src s) (f.ast a) := fun s a h => by
  have := (f.cst ⟨(s, a), h⟩).2
  rwa [show (f.cst ⟨(s, a), h⟩).1.1 = f.src s from f.yield_cst _,
    show (f.cst ⟨(s, a), h⟩).1.2 = f.ast a from f.ast_cst _] at this

/-- A fixed-carrier witness morphism between canonical spans is sound for the relations. -/
theorem over_sound_of_canonical {S : Type u} {X Y : ParseAST.CarrierObj.{u, u} S}
    (f : (ParseCSTOver.canonical S).obj X ⟶ (ParseCSTOver.canonical S).obj Y) :
    ParseAST.Sound X.rel Y.rel f.ast := fun s a h => by
  have := (f.cst ⟨(s, a), h⟩).2
  rwa [show (f.cst ⟨(s, a), h⟩).1.1 = s from f.yield_cst _,
    show (f.cst ⟨(s, a), h⟩).1.2 = f.ast a from f.ast_cst _] at this

/-- A sound square out of a support lifts to a witness morphism into the canonical span. -/
theorem total_sound_of_hom_canonical {X : ParseCSTTotal.{u}} {Y : ParseAST.Obj.{u, u}}
    (f : X ⟶ ParseCSTTotal.canonical.obj Y) :
    ∀ ⦃s a⦄, ParseCST.support X.cst s a → Y.rel (f.src s) (f.ast a) :=
  fun _ _ ⟨c, hy, ha⟩ => by
    subst hy; subst ha
    have := (f.cst c).2
    rwa [show (f.cst c).1.1 = f.src (X.cst.yield c) from f.yield_cst _,
      show (f.cst c).1.2 = f.ast (X.cst.ast c) from f.ast_cst _] at this

/-- A witness morphism into a fixed-carrier canonical span bounds the support. -/
theorem over_sound_of_hom_canonical {S : Type u} {X : ParseCSTOver S}
    {Y : ParseAST.CarrierObj.{u, u} S} (f : X ⟶ (ParseCSTOver.canonical S).obj Y) :
    ParseAST.Sound (ParseCST.support X.cst) Y.rel f.ast :=
  fun _ _ ⟨c, hy, ha⟩ => by
    subst hy; subst ha
    have := (f.cst c).2
    rwa [show (f.cst c).1.1 = X.cst.yield c from f.yield_cst _,
      show (f.cst c).1.2 = f.ast (X.cst.ast c) from f.ast_cst _] at this

end Silmaril.Proofs.Formats.Parser.Erasure
