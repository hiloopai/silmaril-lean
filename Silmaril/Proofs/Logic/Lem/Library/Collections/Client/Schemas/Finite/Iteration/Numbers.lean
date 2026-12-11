module

public import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Iteration.Closed.Defs

public section
namespace Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Iteration.Proofs
open Core Elaboration Literals Equations Enumeration Comprehension
open CrossTarget.Scheduled (SpecPolicy)

private theorem separate (o : Op) : o.slot.owner ≠ "Num" := by cases o <;> decide +kernel

variable {t r fs} (p : Standard.Prepared t) (b : DevelopmentWith r p.types fs)

theorem installed (gov : SpecPolicy p r) (o : Numbers.Op (Numbers.Rational.types p.types))
    (owner : o.owner = "Num") (key : p.numbers.lookup o.key = some o)
    (has : b.files.jobs.any (Numbers.Agreement.installs o.key)) : o.Realized b.world.frame := by
  obtain ⟨j, atJob, found⟩ := List.any_eq_true.mp has
  unfold Numbers.Agreement.installs at found
  split at found
  · rename_i s l x ty pub
    obtain ⟨path,rfl⟩ := of_decide_eq_true found
    have name := congrArg (fun k : Key => k.getLastD "") path
    simp [Scope.key, Numbers.Op.key] at name
    rw [name] at atJob
    refine (p.numberIn b atJob (path.symm ▸ key) ?_).2
    intro w v site
    rcases gov site with base | ⟨lib, _, law⟩
    · exact base
    · exfalso
      generalize o.publication = pub at law
      cases law with
      | op _ _ _ _ _ _ src =>
        cases src with
        | spec _ _ matchKey =>
          exact separate _ ((Option.some.inj (congrArg List.head? (matchKey.symm.trans path))).trans owner)
  · cases found

theorem mod_value {w : World} (v : w.frag.Const ⟨0,binary⟩)
    (found : w.lookup (modulo p).key = some ⟨_,v⟩) (ok : (modulo p).Realized w.frame) (δ : TyEnv 0) :
    w.runtime _ v δ = Nat.mod := by
  cases Subsingleton.elim δ (Fin.elim0 : TyEnv 0)
  obtain ⟨hd, u, named, law⟩ := ok
  have e : v = u := eq_of_heq (Sigma.mk.inj (Option.some.inj (found.symm.trans named))).2
  rw [e]
  have transport {D : TypeModel} (hh : w.types = D) :
      w.runtime _ u Fin.elim0 = w.runtimeAt hh _ u Fin.elim0 := by cases hh; rfl
  exact (transport hd).trans (law _)

end Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Iteration.Proofs
