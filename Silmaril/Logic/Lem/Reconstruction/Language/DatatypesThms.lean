module

public import Silmaril.Logic.Lem.Reconstruction.Language.DatatypesMeaning
import Silmaril.Proofs.Logic.Lem.Reconstruction.Language.Datatypes

/-! # Type group signatures, specialization and semantic obstructions -/

public section
namespace Silmaril.Logic.Lem.Reconstruction.Language.Datatypes
open Core Elaboration

variable {g : Store} {s : Scope} {ds : List Surface.TypeDef} {n : Nat}

/-- A field or abbreviation sees only the core heads and the actual
lexical type namespace. -/
theorem visible {k e} (h : (k, e) ∈ (environment s ds).visible) :
    (k, e) ∈ Datatype.Source.Env.initial.visible ∨ s.visible.typeBindingAt k = some e ∨
      ∃ c, s.visible.typeAt k = some c ∧ (ledger s ds).visible.lookup (c.modulePath ++ [c.name]) = some e :=
  Proofs.visible h

namespace Group
variable (a : Group g s ds) (X : Instance ds n)

theorem signatures_iff {k q} : (k, q) ∈ a.signatures ↔
    ∃ (d : {d // d ∈ ds}) (i : Fin (ctors d).length), k = s.key ((ctors d).get i).1.val ∧ q = (a.ctor d i).signature :=
  Proofs.signatures a

theorem constructor_type (i : X.Tag) :
    (((a.ctor X.d i).binding.body.erase X.sizes).subst X.types) = Ty.arrows (X.args a i) (X.parent s.path) :=
  Proofs.constructor_type a X i

theorem selector_type (j : X.Field) :
    (((a.field X.d j).binding.body.erase X.sizes).subst X.types) = .arr (X.parent s.path) (X.field a j) :=
  Proofs.selector_type a X j

/-- A later lexical lookup of either kind of constructor justifies a
pattern on exactly the written argument domains, in source order. -/
theorem pattern {ns : Namespace} {p : Surface.Path} {values : List (Key × Scheme)} (i : X.Tag)
    (vis : ns.constructorAt (components p) = some (X.key s.path i))
    (seen : values.lookup (X.key s.path i) = some ⟨_, (a.ctor X.d i).binding.body.erase X.sizes⟩ ∨
      values.lookup (X.key s.path i) = none ∧ ∃ m, ns.ContainsModule (components p).dropLast m ∧
        m.symbols.indexedConstructors.lookup (X.key s.path i) = some (a.ctor X.d i).binding) :
    Patterns.Constructor ns values p (X.key s.path i) (List.ofFn (X.args a i)) (X.parent s.path) :=
  Proofs.pattern a X i vis seen

theorem selector {ns : Namespace} {p : Surface.Path} {k} (j : X.Field)
    (vis : ns.fieldAt (components p) = some k)
    (seen : ns.HasSelectorAt p (X.parent s.path) ((a.field X.d j).binding.specialize X.sizes)) :
    Patterns.Selector ns p k (X.parent s.path) (X.field a j) :=
  ⟨vis, _, seen, X.types, a.selector_type X j⟩

variable {D : TypeModel} (I : Inputs D) (V : Valuation D a.publish)

theorem node_eq_iff (h : a.Means I V) (δ : TyEnv n) (x y : a.Payload δ X D) :
    a.node I δ X x = a.node I δ X y ↔ x = y :=
  ⟨fun eq => (h.variants δ X x.1.pos).1 eq, congrArg (a.node I δ X)⟩

/-- A variant whose every tag requires a direct child at this same
instance cannot have a pointed carrier with coverage and induction. -/
theorem no_loop (δ : TyEnv n) (has : (ctors X.d).length > 0)
    (blocked : ∀ i : X.Tag, ∃ j, X.args a i j = X.parent s.path) : ¬ a.Means I V :=
  Proofs.no_loop a X I V δ has blocked

end Group
end Silmaril.Logic.Lem.Reconstruction.Language.Datatypes
