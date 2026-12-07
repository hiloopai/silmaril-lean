module

public import Silmaril.Cerberus.Bmc.Cat.RC11.Defs
public import Mathlib.Logic.Equiv.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.Cat.RC11

/-- Primitive inputs of the actual `hb ; eco` dependency cone. `id` and
`rfInv` are derived, and `m` is computed from `r` and `w`. -/
def coherenceRelations : List BaseRel := [.po, .asw, .loc, .rf, .co]
def coherenceSets : List BaseSet := [.r, .w, .i, .na, .rel, .acq, .acqRel, .sc]

structure CoherenceSupport {n m : Nat} (e : Fin n ≃ Fin m) (x : Env n) (y : Env m) : Prop where
  active : ∀ a, x.active a = y.active (e a)
  sets : ∀ s ∈ coherenceSets, ∀ a, x.active a = true → x.set s a = y.set s (e a)
  relations : ∀ r ∈ coherenceRelations, ∀ a b, x.active a = true → x.active b = true →
    x.rel r a b = y.rel r (e a) (e b)

namespace CoherenceSupport

def check {n m : Nat} (e : Fin n ≃ Fin m) (x : Env n) (y : Env m) : Bool :=
  let vs := vertices n
  (vs.all fun a => x.active a == y.active (e a)) &&
  (coherenceSets.all fun s => vs.all fun a => !x.active a || x.set s a == y.set s (e a)) &&
  (coherenceRelations.all fun r => vs.all fun a => vs.all fun b =>
    !(x.active a && x.active b) || x.rel r a b == y.rel r (e a) (e b))

end CoherenceSupport
end Silmaril.Cerberus.Bmc.Cat.RC11
