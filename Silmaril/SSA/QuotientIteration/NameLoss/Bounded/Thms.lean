module

public import Silmaril.SSA.QuotientIteration.NameLoss.Thms
public import Silmaril.SSA.QuotientIteration.Bounded.Thms

/-! # Which round is excluded by the bound on return names? -/

@[expose] public section

namespace Silmaril.SSA.QuotientIteration.NameLoss

open _root_.SSA Nom PoolBisim Pool.PoolTraces.Uniformity
open scoped Pool.PoolTraces.Uniformity

/-- No change of safe representatives can give the linked family a
common bound. Otherwise uniformity would contradict the pool observations. -/
theorem no_bounded_source :
    ¬ ∃ c s, Lift g.run c ∧ Bounded.Bound machine sem s c := by
  rintro ⟨c, s, hc, hs⟩
  exact separates (Bounded.dagger_of_bound hyp hc hs forget_adm commutes (0, 0))

theorem bounded_target : ∃ s, Bounded.Bound machine sem s target :=
  Bounded.lift_discrete hyp (by rintro π (y | x) <;> rfl) (Lift.ofTree target_adm target_safe)

/-- Fresh cell allocation and a blocked child are allowed. Feedback uses
only the natural-number index. -/
noncomputable def rankedFamily : ℕ → (Bounded.model hyp).T (Unit ⊕ ℕ) :=
  Bounded.realize (k := f) (Lift.ofTree target_adm target_safe) bounded_target

theorem admitted : (Bounded.model hyp).Adm rankedFamily :=
  ⟨_, Bounded.represents_realize (k := f) (Lift.ofTree target_adm target_safe) bounded_target⟩

theorem ranked_dagger (n : ℕ) :
    Bounded.observe hyp ((Bounded.model hyp).dagger rankedFamily n) = (Arrow.dagger hyp f).run n :=
  (Bounded.observe_dagger hyp admitted (Lift.ofTree target_adm target_safe) n).trans
    ((Lift.dagger hyp (f := f) (Lift.ofTree target_adm target_safe)).2 n).2

end Silmaril.SSA.QuotientIteration.NameLoss
