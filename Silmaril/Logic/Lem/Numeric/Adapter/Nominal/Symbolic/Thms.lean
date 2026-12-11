module

public import Silmaril.Logic.Lem.Numeric.Adapter.Resolve
public import Silmaril.Logic.Lem.Elaboration.Shape.Pattern
public import Silmaril.Logic.Lem.Numeric.Shallow.Indexed
import Silmaril.Proofs.Logic.Lem.Numeric.SymbolicGrouping

/-! # Symbolic tuple keys at each admitted size assignment -/

public section
namespace Silmaril.Logic.Lem.Numeric.Adapter
open Elaboration (World Namespace components)
open Pattern.Linker.Keys (ConstructorScheme)
variable {n k : Nat} {cs : List (Constraint k)} {w : World} {ns : Namespace} {p : Surface.Path}
  {g : Global w.frame.frag n cs} {key : Ty n k}

/-- Every grouped reference still selects the original symbol at all sizes. -/
theorem KeyReference.reference {w : Elaboration.Frame} {g : Global w.frag n cs}
    (h : KeyReference w ns p g key) : Reference w ns p g :=
  Proofs.reference h

/-- An exclusive family determines the actual reference at every assignment by one pair of symbolic substitutions. -/
theorem Reference.atFamily {w : Elaboration.Frame} {g : Global w.frag n cs} {x : Elaboration.Key}
    {f : Family w.frag} (h : Reference w ns p g) (hk : ns.Resolves (components p) x)
    (exclusive : w.lookup x = none) (found : w.familyAt x = some f) :
    ∃ (τ : Fin f.arity → Ty n k) (σ : Fin f.lengths → Core.NumExpr k)
      (valid : ∀ ν, Satisfies cs ν → Satisfies f.scheme.ranges (fun i => (σ i).eval ν)),
      ∀ ν ok, (g.atSize ν ok).val = ⟨_, f.symbol _ (valid ν ok), fun i => (τ i).erase ν⟩ :=
  Proofs.atFamily h hk exclusive found

/-- At any admitted assignment where the original scheme is ambiguous,
the exact symbol and grouped arrow agree with the ordinary pattern
reader for the nominal result. The last equality removes only the tuple tags. -/
theorem KeyReference.at_member (h : KeyReference w.frame ns p g key)
    (ν : Assignment k) (ok : Satisfies cs ν) (amb : ¬ TupleShape.clear (g.atSize ν ok).val.scheme.body) :
    ∃ (b : Elaboration.Shape.IndexedMember) (μ : Assignment b.parent.numArity) (τ : Fin b.parent.arity → Core.Ty n),
      (∃ (x : Elaboration.Key) (hom : Core.Hom (Scheme.mk [] b.body).fragment w.frag) (bound : Satisfies [] μ),
        ns.Resolves (components p) x ∧ w.familyAt x = some ⟨_, _, ⟨[], b.body⟩, hom⟩ ∧
        (g.atSize ν ok).val = ⟨_, hom _ (.mk μ bound), τ⟩) ∧
      ConstructorScheme w ns p (.named b.parent μ τ) (b.specialize μ) ∧
      key.erase ν = ((b.specialize μ).key.val).subst τ ∧
      TupleShape.Valid (key.erase ν) ∧ TupleShape.lower (key.erase ν) = g.type.erase ν :=
  Proofs.at_member h ν ok amb

end Silmaril.Logic.Lem.Numeric.Adapter

namespace Silmaril.Logic.Lem.Numeric.Source

variable {F : Core.Fragment} {s : Signature} {gs : Resolution F s} {ls : Locals s}
  {a key : s.params.Ty} {t : Expr F s.scheme.ranges (ctx ls) a}

/-- A flat tuple cannot supply a binary pair or conversely. The
conclusion survives conversions and needs only one admitted assignment. -/
theorem LowersIn.tuple_arity {xs : List Surface.Expr} (h : LowersIn gs ls (.tuple xs) t key)
    (ν : Assignment s.params.sizes.length) (ok : Satisfies s.scheme.ranges ν)
    {ks : List s.params.Ty} (known : key.erase ν = (TupleShape.Symbolic.tuple ks).erase ν) :
    xs.length = ks.length :=
  Proofs.tuple_arity h ν ok known

/-- The result is the value of the first field paired with the right
associated tail, in every environment and at every admitted assignment. -/
theorem LowersIn.components {x y : Surface.Expr} {xs : List Surface.Expr} (h : LowersIn gs ls (.tuple (x :: y :: xs)) t key)
    (ν : Assignment s.params.sizes.length) (ok : Satisfies s.scheme.ranges ν) :
    ∃ (A B d r : s.params.Ty) (u : Expr F s.scheme.ranges (ctx ls) A)
        (v : Expr F s.scheme.ranges (ctx ls) B),
      LowersIn gs ls x.val u d ∧ LowersIn gs ls (if xs.isEmpty then y.val else .tuple (y :: xs)) v r ∧
      a.erase ν = .prod (A.erase ν) (B.erase ν) ∧
      ∀ (T : Core.TypeModel) (M : @Core.Model (Vector.types T) F) δ ρ,
        HEq (t.eval M ν ok δ ρ) (u.eval M ν ok δ ρ, v.eval M ν ok δ ρ) :=
  Proofs.components h ν ok rfl

/-- The function and operand share the same domain key. Evaluating
the checked call applies that function to that operand, even through
arithmetic conversions. -/
theorem LowersIn.at_application {f x : Surface.Expr} (h : LowersIn gs ls (.app f x) t key)
    (ν : Assignment s.params.sizes.length) (ok : Satisfies s.scheme.ranges ν) :
    ∃ (A B d r : s.params.Ty) (u : Expr F s.scheme.ranges (ctx ls) (.arr A B))
        (v : Expr F s.scheme.ranges (ctx ls) A),
      LowersIn gs ls f.val u (.arr d r) ∧ LowersIn gs ls x.val v d ∧
      key.erase ν = r.erase ν ∧ a.erase ν = B.erase ν ∧
      ∀ (T : Core.TypeModel) (M : @Core.Model (Vector.types T) F) δ ρ,
        HEq (t.eval M ν ok δ ρ) ((u.eval M ν ok δ ρ) (v.eval M ν ok δ ρ)) :=
  Proofs.at_application h ν ok rfl

end Silmaril.Logic.Lem.Numeric.Source

namespace Silmaril.Logic.Lem
open Elaboration (World Extension components)
open Standard.Variant.Indexed (Exported)
variable {w v : World} {g : Datatype.Indexed.Schema} {i : g.header.Index} {c : g.group.Tag i}
  {x : String} (E : Exported w g) (name : (g.group.body i).constructorName c = some x)
  (sized : (g.heads i).numArity ≠ 0)

include name sized in
/-- The symbolic occurrence itself denotes the injection of this
member under all caller assignments and carrier environments.
The width substitution is fixed before either is chosen. -/
theorem Numeric.Adapter.Reference.eval_indexed {ns path n k} {cs : List (Numeric.Constraint k)}
    {u : Numeric.Global v.frame.frag n cs} (r : Numeric.Adapter.Reference v.frame ns path u)
    (e : Extension w v) (key : ns.Resolves (components path) (g.header.modulePath ++ [x]))
    (exclusive : v.lookup (g.header.modulePath ++ [x]) = none) :
    letI := w.types
    ∃ (τ : Fin (g.heads i).arity → Numeric.Ty n k) (σ : Fin (g.heads i).numArity → Core.NumExpr k),
      ∀ ν ok (δ : Core.TyEnv n),
        let μ := fun j => (σ j).eval ν
        let args := fun j => (τ j).erase ν
        let carriers := fun j => (args j).denote δ
        let ref := (u.atSize ν ok).val
        u.type.erase ν = (g.labels.ctorTy i c μ).subst args ∧
        HEq (v.runtimeAt e.types_eq _ ref.sym (fun j => (ref.args j).denote δ))
          (Core.Curried.curry carriers _ _ (E.layout.make i (μ, carriers) c)) :=
  Numeric.Adapter.Proofs.eval_indexed E name sized r e key exclusive

end Silmaril.Logic.Lem
