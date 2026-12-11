module

public import Silmaril.Logic.Lem.Numeric.Adapter.Standard.Thms
public import Silmaril.Logic.Lem.Resolution.Thms

public section
namespace Silmaril.Logic.Lem.Numeric.Source.Meaning.Varying.Proofs
open Elaboration (World Namespace Key components publicNames)
open Adapter (Imported Calls)
variable {w : World} {ns : Namespace} {p : Surface.Path} {k : Key} {f : Family w.frag}
  {sizes : List Nat} {args : List (Core.Ty 0)} {a : Core.Ty 0}

private theorem explicit {r} (c : Calls w r) (key : ns.Resolves (components p) k) (found : w.familyAt k = some f)
    {u : Imported w ns p sizes args a} (run : c.explicit ns p sizes args a = .ok u)
    (hs : f.lengths = sizes.length) (ht : f.arity = args.length)
    (ok : Satisfies f.scheme.ranges (fun i => sizes.get (Fin.cast hs i)))
    (eq : (f.scheme.body.erase (fun i => sizes.get (Fin.cast hs i))).subst (fun i => args.get (Fin.cast ht i)) = a) :
    u.term = (Core.Ref.mk _ (f.symbol _ ok) (fun i => args.get (Fin.cast ht i))).term eq := by
  subst a
  simp only [Calls.explicit, key.resolve, bind, Except.bind] at run
  split at run
  · rename_i missing
    cases found.symm.trans missing
  · rename_i f' found'
    cases Option.some.inj (found.symm.trans found')
    simp only [dite_eq_left hs, dite_eq_left ht, dite_eq_left ok] at run
    split at run
    · cases run; rfl
    · cases run

variable {t : Surface.Target} {ss : Elaboration.Sources} (d : Standard.Linked t ss)
  {f : Family d.development.world.frag} {u : Imported d.development.world (publicNames d.development.exports) p sizes args a}

theorem specialize_code (key : (publicNames d.development.exports).Resolves (components p) k)
    (found : d.development.world.familyAt k = some f) (run : d.specialize p sizes args a = .ok u) :
    ∃ (hs : f.lengths = sizes.length) (ht : f.arity = args.length),
      let ν := fun i => sizes.get (Fin.cast hs i)
      let τ := fun i => args.get (Fin.cast ht i)
      ∃ (ok : Satisfies f.scheme.ranges ν) (eq : (f.scheme.body.erase ν).subst τ = a),
        u.term = (Core.Ref.mk _ (f.symbol ν ok) τ).term eq := by
  obtain ⟨_, _, hs, ht, ok, eq⟩ := (Adapter.standard_specialize_at d key found).mp ⟨u, run⟩
  simp only [Standard.Linked.specialize, key.resolve, bind, Except.bind] at run
  split at run
  · cases run
  · exact ⟨hs, ht, ok, eq.symm, explicit _ key found run hs ht ok eq.symm⟩

end Silmaril.Logic.Lem.Numeric.Source.Meaning.Varying.Proofs
