module

public import Silmaril.Logic.Lem.CrossTarget.Compound.Check
import Mathlib.Data.List.Nodup

public section
namespace Silmaril.Logic.Lem.Library.Word.Agreement.Selected.Proofs
open Core CrossTarget Elaboration

variable {l r : World} {s : Scheme}

private theorem at_heq {D : TypeModel} (e : r.types = D) (c : r.frag.Const s) :
    HEq (r.runtimeAt e s c) (r.runtime s c) := by cases e; rfl

theorem saved {types : l.types = r.types} {x : Body l.frag s} {y : Body r.frag s}
    {a : l.frag.Const s} {b : r.frag.Const s}
    (left : ∀ δ, l.runtime s a δ = @Term.value _ l.types _ _ l.runtime x δ)
    (right : ∀ δ, r.runtime s b δ = @Term.value _ r.types _ _ r.runtime y δ)
    (h : Compound.Agree types x y) : HEq (l.runtime s a) (r.runtime s b) := by
  have atD {D : TypeModel} (e : r.types = D) :
      r.runtimeAt e s b = @Term.value _ D _ _ (r.runtimeAt e) y := by cases e; exact funext right
  have eq : l.runtime s a = r.runtimeAt types.symm s b :=
    (funext left).trans ((funext fun δ => h δ _).trans (atD types.symm).symm)
  exact (heq_of_eq eq).trans (at_heq types.symm b)

theorem source {ss t k kind ts n e} {d : Standard.Linked t ss}
    (src : InSources d.source.inputs k (.claim kind ts n e)) (sel : selected t (claimTargets kind ts))
    (nd : (d.development.obligations.map (·.key)).Nodup)
    (q : Shallow.NamedObligation d.development (k ++ [n.val])) :
    q.claim.kind = kind ∧ q.claim.source = e := by
  obtain ⟨a, ha, ka, eq⟩ := d.development.claimed src sel
  rw [List.inj_on_of_nodup_map nd (List.mem_of_find?_eq_some q.found) ha (q.key_eq.trans ka.symm)]
  exact eq

end Silmaril.Logic.Lem.Library.Word.Agreement.Selected.Proofs
