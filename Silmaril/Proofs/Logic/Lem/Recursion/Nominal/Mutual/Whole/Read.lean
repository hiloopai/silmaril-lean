module

public import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Written.Linked
public import Silmaril.Logic.Lem.Standard.Thms

public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Whole.Proofs
open Elaboration
variable {P : Datatype.Adapter.Prepared} {r : Elaboration.Rules} {t : Surface.Target}
    {want : Elaboration.Key → Bool} {w : World} {s : Scope} {d : Surface.Decl} {p : Publication}

theorem datatype (a : Standard.Prepared t) {l ds} (hr : w.rules = some ((Written.rules a.groups t want).union a.rules rfl))
    (i : CheckedInstallation w s ⟨l, .types ds⟩ p) (path : s.path ≠ ["Num"] ∧ s.path ≠ ["Machine_word"]) :
    Datatype.Adapter.Declaration a.groups w.frame s ⟨l, .types ds⟩ p i.world.frame := by
  obtain ⟨r, h, policy⟩ := i.justified
  have eq := Option.some.inj (h.symm.trans hr)
  subst r
  refine a.datatypeDecl ?_ ?_ (fun bad => (path.2 bad).elim)
  · rcases policy with (no | direct) | ⟨cs, step | std, _⟩
    · exact no.elim
    · exact .inl direct
    · obtain ⟨x, _⟩ := step
      obtain ⟨_, impossible, _⟩ := x.site
      cases impossible
    · exact .inr ⟨cs, std⟩
  · intro x c _ bad
    cases bad with
    | intro h => exact path.1 h

end Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Whole.Proofs
