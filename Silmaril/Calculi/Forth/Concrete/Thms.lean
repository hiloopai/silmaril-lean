module

public import Silmaril.Calculi.Forth.Concrete.Defs
public import Silmaril.Calculi.Forth.Thms
import Silmaril.Proofs.Calculi.Forth.Concrete

public section

namespace Silmaril.Calculi.Forth.Concrete

/-- Text succeeds exactly when compilation succeeds and the compiled entry
point evaluates to the reported stack in the abstract semantics. -/
theorem interpret_ok_iff (src : String) (input output : List Int) :
    (∃ n, interpret src n input = .ok output) ↔
      ∃ p, parse src = .ok p ∧ Eval p.machine ⟨p.main, input, []⟩ (.ok output) :=
  Proofs.interpretOk src input output

end Silmaril.Calculi.Forth.Concrete
