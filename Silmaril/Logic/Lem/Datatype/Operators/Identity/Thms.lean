module

public import Silmaril.Logic.Lem.Datatype.Operators.Identity.Defs
import Silmaril.Proofs.Logic.Lem.Datatype.Operators.Identity

/-! # Exact comparison of datatype primitives at a given scheme -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Group
open Core
variable {H : Header} {G : Group H}

theorem Sym.code_inj {s : Scheme} {x y : G.Sym s} (h : x.code = y.code) : x = y :=
  Proofs.code_inj h

instance {s : Scheme} : DecidableEq (G.Sym s) := fun x y =>
  decidable_of_iff (x.code = y.code) ⟨Sym.code_inj, congrArg Sym.code⟩

end Silmaril.Logic.Lem.Datatype.Group
