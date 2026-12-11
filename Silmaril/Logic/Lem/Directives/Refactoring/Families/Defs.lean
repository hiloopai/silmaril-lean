module

public import Silmaril.Logic.Lem.Directives.Refactoring.Variants

/-! # Agreement of numerical families at all assignments -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Refactoring
open Core Elaboration

namespace Families
variable {l r : World} {n m : Nat} {a : Numeric.Scheme n m}

def At (w : World) (k : Key) (x : Hom a.fragment w.frag) : Prop :=
  w.familyAt k = some ⟨n, m, a, x⟩

/-- A single joint profile, with no range exclusions. The reduct
compares functions on the entire indexed signature, including instances
whose different numerical arguments erase to the same Core type. -/
def Agrees (l r : World) (p q : Key) : Prop :=
  ∃ (n m : Nat) (a : Numeric.Scheme n m) (x : Hom a.fragment l.frag) (y : Hom a.fragment r.frag),
    At l p x ∧ At r q y ∧ a.ranges = [] ∧ CrossTarget.ambiguous a.body = false ∧
      (Development.runtime l).reduct x = (Development.runtime r).reduct y

end Families
end Silmaril.Logic.Lem.Directives.Refactoring
