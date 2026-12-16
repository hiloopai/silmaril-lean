module

public import Silmaril.SSA.AssertionPowerset.OrderExample.Defs
import Silmaril.Proofs.SSA.AssertionPowerset.OrderExample.Laws

@[expose] public section

namespace Silmaril.SSA.AssertionPowerset.OrderExample

open _root_.SSA SSA.SepAlg

theorem valid : spec.Valid :=
  Proofs.valid

theorem independent (f g : Bool) (a b : PUnit) :
    Commutes Set.univ (spec.impl.eop f a) (spec.impl.eop g b) :=
  Proofs.independent f g a b

theorem exchange_typing_fails : spec.Typed fg pre post ∧ ¬ spec.Typed gf pre post :=
  Proofs.exchange_typing_fails

theorem both_return (γ : spec.Env []) :
    spec.run fg γ .unit = ret (0, 0) ∧ spec.run gf γ .unit = ret (0, 0) :=
  Proofs.both_return γ

end Silmaril.SSA.AssertionPowerset.OrderExample
