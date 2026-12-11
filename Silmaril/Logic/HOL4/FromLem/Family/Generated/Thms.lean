module

public import Silmaril.Logic.HOL4.FromLem.Family.Generated.Defs
public import Silmaril.Logic.HOL4.FromLem.Family.Model.Thms
import Silmaril.Proofs.Logic.HOL4.FromLem.Family.Generated.Names

/-! # A separated, executable vocabulary at every parameter count -/

@[expose] public section
namespace Silmaril.Logic.HOL4.FromLem.Family
namespace Generated

theorem injective : Function.Injective key := Proofs.injective

theorem arity (x : Nominal) : ops (key x) = some x.1.arity := Proofs.arity x

def library : Library ops where
  num := rfl
  list := rfl
  prod := rfl
  name := key
  arity := arity
  external _ := by exact (by decide : "LemTypes" ≠ "min")

theorem separated : library.Separated where
  inj := injective
  num _ h := (by decide : "LemTypes" ≠ "num") (congrArg QName.thy h)
  list _ h := (by decide : "LemTypes" ≠ "list") (congrArg QName.thy h)
  prod _ h := (by decide : "LemTypes" ≠ "pair") (congrArg QName.thy h)

theorem parameter_injective {n} :
    Function.Injective (fun i : Fin n => QName.mk "LemParameters" ("t" ++ i.val.repr)) :=
  Proofs.parameter_inj

def parameters (n : Nat) : Parameters library n where
  key i := ⟨"LemParameters", "t" ++ i.val.repr⟩
  visible _ := rfl
  external _ := by exact (by decide : "LemParameters" ≠ "min")
  notNum _ h := (by decide : "LemParameters" ≠ "num") (congrArg QName.thy h)
  notNamed _ _ h := (by decide : "LemParameters" ≠ "LemTypes") (congrArg QName.thy h)
  injective := parameter_injective

end Generated

/-- Use the same qualified type names across layouts. Interpreting free
parameters still requires choosing a model at each pointed assignment. -/
def generated : Supply := fun n => ⟨_, Generated.library, Generated.separated, Generated.parameters n⟩

end Silmaril.Logic.HOL4.FromLem.Family
