module

public import Silmaril.Logic.Lem.Datatype.Adapter.Observation.Thms
public import Silmaril.Logic.Lem.Pattern.Linker.Keys.Results.Thms

/-! # The source arrow of an imported, length-indexed constructor -/

public section
namespace Silmaril.Logic.Lem.Datatype.Adapter
open Core Elaboration
open Pattern.Linker.Keys (ConstructorScheme Domains)

variable {w : World} {ns : Namespace} {ps ls : List String} {Γ : Ctx ps.length ls.length}
  {δ : Shape.Locals Γ} {p : Surface.Path} {id : Elaboration.Key}

/-- The ordered arguments of a first-class constructor are exactly
the declared symbolic payloads at one simultaneous specialization. -/
theorem IndexedName.arrow_iff (idx : IndexedName w ns p id) (free : ls.finIdxOf? p.root.val = none)
    {x : Shape.IndexedMember} {items : List (Numeric.Ty x.parent.arity x.parent.numArity)}
    (decl : x.key.val = items.foldr Numeric.Ty.arr (.named x.parent NumExpr.var Numeric.Ty.param))
    (ν : Numeric.Assignment x.parent.numArity) (τ : Fin x.parent.arity → Ty ps.length)
    (known : ConstructorScheme w ns p (.named x.parent ν τ) (x.specialize ν))
    (ds : List (Ty ps.length)) (amb : ¬TupleShape.clear (ds.foldr Ty.arr (.named x.parent ν τ))) :
    Shape.Grouping w ns ps ls Γ δ (.ident p) (ds.foldr Ty.arr (.named x.parent ν τ)) ↔
      (∀ i, TupleShape.Valid (τ i)) ∧ ds = items.map (fun a => (a.erase ν).subst τ) := by
  simp only [idx.grouping_iff free amb, resultType_foldr, argumentTypes_foldr, resultType, argumentTypes, List.append_nil]
  exact Domains.indexed_iff decl ν τ known ds

end Silmaril.Logic.Lem.Datatype.Adapter
