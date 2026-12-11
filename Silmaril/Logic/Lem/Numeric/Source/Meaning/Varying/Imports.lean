module

public import Silmaril.Logic.Lem.Numeric.Adapter.Standard.Thms
import Silmaril.Proofs.Logic.Lem.Numeric.Source.Meaning.Varying.Imports

/-! # Public specialization preserves both ordered lists, including hidden sizes -/

public section
namespace Silmaril.Logic.Lem.Numeric.Source.Meaning.Varying
open Elaboration (Key components publicNames)
open Adapter (Imported)
variable {p : Surface.Path} {k : Key} {sizes : List Nat} {args : List (Core.Ty 0)} {a : Core.Ty 0}
  {t : Surface.Target} {ss : Elaboration.Sources} (d : Standard.Linked t ss)
  {f : Family d.development.world.frag} {u : Imported d.development.world (publicNames d.development.exports) p sizes args a}

theorem specialize_code (key : (publicNames d.development.exports).Resolves (components p) k)
    (found : d.development.world.familyAt k = some f) (run : d.specialize p sizes args a = .ok u) :
    ∃ (hs : f.lengths = sizes.length) (ht : f.arity = args.length),
      let ν := fun i => sizes.get (Fin.cast hs i)
      let τ := fun i => args.get (Fin.cast ht i)
      ∃ (ok : Satisfies f.scheme.ranges ν) (eq : (f.scheme.body.erase ν).subst τ = a),
        u.term = (Core.Ref.mk _ (f.symbol ν ok) τ).term eq :=
  Proofs.specialize_code d key found run

/-- The syntactic result works in any table, even with new carriers.
The source and target interpretation must still use the same table. -/
theorem specialize_value (key : (publicNames d.development.exports).Resolves (components p) k)
    (found : d.development.world.familyAt k = some f) (run : d.specialize p sizes args a = .ok u)
    {D : Core.TypeModel} (M : @Core.Model D d.development.world.frag) :
    Adapter.InstanceValue M f sizes args u.term := by
  obtain ⟨hs, ht, ok, eq, code⟩ := specialize_code d key found run
  rw [code]
  exact ⟨hs, ht, ok, eq.symm, by subst a; exact cast_heq _ _⟩

end Silmaril.Logic.Lem.Numeric.Source.Meaning.Varying
