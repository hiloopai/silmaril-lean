module

public import Silmaril.Logic.Lem.Library.Numbers.Emitted.Joint.Power
import Silmaril.Logic.Lem.Shallow.Notation
import all Init.Data.String.Defs

namespace Silmaril.Logic.Lem.Library.Numbers.Emitted.Joint.Proofs
open Core Reals Recursion
open scoped Shallow
variable {t ss} {d : Standard.Linked t ss}

private theorem lookup (on : Adapter.prover t) (b : Bool) :
    d.prepared.numbers.lookup (ratOp d b).key = some (ratOp d b) := by
  have h : t = .hol ∨ t = .isabelle := by cases t <;> first | exact Or.inl rfl | exact Or.inr rfl | cases on
  rcases h with rfl | rfl <;> cases b <;> lem_rfl

private theorem actual (on : Adapter.prover t) {b} (m : RatMethod d b) :
    Reals.source d m.term = (ratOp d b).value := by
  obtain ⟨_,c,hc,hv⟩ := Agreement.installed d m.job (lookup on b)
  cases eq_of_heq (Sigma.mk.inj (Option.some.inj (m.found.symm.trans hc))).2
  let _ := Source.D d
  let M := d.development.world.runtimeAt (Source.types d)
  have hr := (Ref.mk (ratOp d b).scheme m.sym Ty.param).eval_term (binary Q).subst_id M Fin.elim0
    (Γ := Fin.elim0) (fun i => i.elim0)
  have val (δ) : HEq ((ratOp d b).run δ) (ratOp d b).value := by
    unfold Op.run atEnv; exact cast_heq _ _
  exact eq_of_heq ((Source.value_heq (Reals.types d) (Source.types d) m.term).trans
    (hr.trans ((heq_of_eq (hv _)).trans (val _))))

public theorem rationalPower (p : RationalPower d) (f : Rat → Int → Rat)
    (h : Operation.rationalPower.Law (t == .isabelle) f) :
    f = Reals.source d p.pos.site.term := by
  rw [Site.solution d _ p.checked,p.one,((ratCheck? d _ _).get p.product).down,actual p.on,
    ((ratCheck? d _ _).get p.quotient).down,actual p.on]
  have on := p.on
  cases t
  all_goals first
    | exact ((Powers.rational_iff Standard.holNumbers (0 : Rat) f).mp h).trans (Signed.run_rational _ _).symm
    | exact ((Powers.rational_iff .isabelle () f).mp h).trans (Signed.run_rational .isabelle ()).symm
    | cases on

end Silmaril.Logic.Lem.Library.Numbers.Emitted.Joint.Proofs
