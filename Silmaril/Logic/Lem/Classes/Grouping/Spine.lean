module

public import Silmaril.Logic.Lem.Classes.Adapter.Keys
public import Silmaril.Logic.Lem.Reconstruction.Shape.Thms

/-! # Constraints on a named Lem application before erasing tuple keys -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Shape
open Core Elaboration

/-- Plain global specialization at the original operands. In particular,
the key substituted at a repeated parameter cannot change between
operands or between an operand and the result. -/
def Call (known : Key → Core.Scheme → Prop) (keys : Schemes) (ns : Namespace)
    (ps ls : List String) (Γ : Ctx ps.length ls.length) (δ : Elaboration.Shape.Locals Γ)
    (p : Surface.Path) (xs : List Surface.Expr) {a : Ty ps.length} (k : TupleShape.Key a) : Prop :=
  ∃ (name : Key) (s : Core.Scheme) (f : Elaboration.Shape.Scheme s) (σ : Fin s.arity → Ty ps.length)
    (args : ∀ i, TupleShape.Key (σ i)) (ds : List (Ty ps.length)),
    ns.Resolves (components p) name ∧ known name s ∧ keys name s = some f ∧
    Classes.Adapter.Domains (Typed known keys ns ps ordinary ls Γ) δ (s.body.subst σ) xs ds a ∧
    Elaboration.Shape.Fits f.val ds none (fun i => (args i).val) k.val

end Silmaril.Logic.Lem.Reconstruction.Shape
