module

public import Silmaril.X86.PureLeaf.CFG.Contract.Defs
import Silmaril.Proofs.X86.PureLeaf.CFG

public section

namespace Silmaril.X86.PureLeaf.CFG

/-- An accepted CFG executes through its first return with the pure IR's
exact register and flag effects, the ABI frame and one return-slot read. -/
theorem check_sound {f : FunctionObject} {p : Program} (h : check f p = true) :
    Correct f p :=
  Proofs.X86.PureLeaf.CFG.check_sound h

theorem Correct.result {f : FunctionObject} {p : Program} {spec : State → BitVec 32}
    (h : Correct f p)
    (value : ∀ s steps result, p.eval s = some (steps, result) →
      (result.read .rax).setWidth 32 = spec s) : ResultCorrect f spec :=
  Proofs.X86.PureLeaf.CFG.result h value

end Silmaril.X86.PureLeaf.CFG
