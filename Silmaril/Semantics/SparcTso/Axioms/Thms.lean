module

public import Silmaril.Semantics.SparcTso.Axioms.Defs
import Silmaril.Proofs.Semantics.SparcTso.Axioms.Examples

/-!
# SPARC TSO axioms: checked example

Kavanagh–Brookes §2.2 (arXiv:1711.00931v4): for the program order
`(x:=2 → x=2) ∥ (x:=3 → x=3)`, the linearisation `x:=2 < x:=3 < x=3 < x=2` is not
TSO-consistent (it violates Va), while `x=2 < x:=2 < x=3 < x:=3`, which is not a
linearisation, is TSO-consistent. Proofs are in
`Silmaril.Proofs.Semantics.SparcTso.Axioms.Examples`.
-/

public section

namespace Silmaril.Semantics.SparcTso.Example22

theorem programOrder : ProgramOrder pomset :=
  Proofs.Semantics.SparcTso.Axioms.example22_programOrder

/-- `x=2 < x:=2 < x=3 < x:=3` is TSO-consistent from every initial state. -/
theorem tso (σ : Unit → Option ℕ) :
    TsoConsistent pomset (fun a b => rankTso a < rankTso b) σ :=
  Proofs.Semantics.SparcTso.Axioms.example22_tso σ

/-- … but it does not extend the program order. -/
theorem tso_not_extends : ¬ ∀ a b, pomset.lt a b → rankTso a < rankTso b :=
  Proofs.Semantics.SparcTso.Axioms.example22_tso_not_extends

/-- `x:=2 < x:=3 < x=3 < x=2` extends the program order … -/
theorem lin_extends : ∀ a b, pomset.lt a b → rankLin a < rankLin b :=
  Proofs.Semantics.SparcTso.Axioms.example22_lin_extends

/-- … but is TSO-consistent from no initial state. -/
theorem lin_not_tso (σ : Unit → Option ℕ) :
    ¬ TsoConsistent pomset (fun a b => rankLin a < rankLin b) σ :=
  Proofs.Semantics.SparcTso.Axioms.example22_lin_not_tso σ

end Silmaril.Semantics.SparcTso.Example22
