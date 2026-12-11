module

public import Silmaril.Logic.Lem.CrossTarget.Compound.Check
import Mathlib.Data.List.Nodup

public section
namespace Silmaril.Logic.Lem.Library.Word.Agreement.Selected.Proofs
open Core CrossTarget Elaboration

theorem source {ss t k kind ts n e} {d : Standard.Linked t ss}
    (src : InSources d.source.inputs k (.claim kind ts n e)) (sel : selected t (claimTargets kind ts))
    (nd : (d.development.obligations.map (·.key)).Nodup)
    (q : Shallow.NamedObligation d.development (k ++ [n.val])) :
    q.claim.kind = kind ∧ q.claim.source = e := by
  obtain ⟨a, ha, ka, eq⟩ := d.development.claimed src sel
  rw [List.inj_on_of_nodup_map nd (List.mem_of_find?_eq_some q.found) ha (q.key_eq.trans ka.symm)]
  exact eq

end Silmaril.Logic.Lem.Library.Word.Agreement.Selected.Proofs
