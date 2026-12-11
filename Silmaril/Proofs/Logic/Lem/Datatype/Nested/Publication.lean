module

public import Silmaril.Logic.Lem.Datatype.Nested.Link.Patterns

public section
namespace Silmaril.Logic.Lem.Datatype.Nested.Link.Matching.Proofs
open Core Elaboration

theorem keys {path E d S} {b : Declaration path E d} (e : b.family = S)
    (xs : S.Tag → String) (names : (publication b).values = List.ofFn xs) (c : b.family.Tag) :
    b.key c = S.path ++ [xs (e ▸ c)] := by
  subst S
  change Adapter.constructorNames [d] = List.ofFn xs at names
  simp [Adapter.constructorNames, b.variant, Source.names] at names
  have same : (fun i : b.family.Tag => (b.constructors.get i).1.val) = xs := by
    apply List.ofFn_inj.mp
    rw [← names]
    change List.ofFn (fun i : Fin b.constructors.length => (b.constructors.get i).1.val) = _
    apply List.ext_getElem <;> simp
  exact congrArg (fun x => path ++ [x]) (congrFun same c)

variable {S : Family} {D : TypeModel} (h : S.Realizes D) (xs : S.Tag → String)
    (ledger : Source.Env) (t : Surface.Target)

variable (w : World)

theorem typeJob {s l ds p} (hr : w.rules = some (policy h xs ledger t))
    (i : CheckedInstallation w s ⟨l, .types ds⟩ p) :
    p.values = List.ofFn xs ∧ Installed S ledger s ⟨l, .types ds⟩ p i.world.frame := by
  obtain ⟨r, eq, ok⟩ := i.justified
  cases Option.some.inj (eq.symm.trans hr)
  rcases ok with (ok | bad) | ⟨cs, bad | ⟨_, _, _, _, _, _, impossible, _⟩, _⟩
  · exact ok
  · exact bad.elim
  · exact bad.elim
  · cases impossible

end Silmaril.Logic.Lem.Datatype.Nested.Link.Matching.Proofs
