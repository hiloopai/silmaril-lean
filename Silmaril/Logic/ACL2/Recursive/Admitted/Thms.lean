module

public import Silmaril.Logic.ACL2.Recursive.Admitted.Defs
public import Silmaril.Logic.ACL2.Recursive.Institution.Thms
public import Silmaril.Logic.ACL2.OrdinalAdmission.Thms
import Silmaril.Proofs.Logic.ACL2.Recursive.Admitted

@[expose] public section

namespace Silmaril.Logic.ACL2.Recursive.AdmittedBlock

variable {W V : World} {M : Model W.signature}

/-- The accepted certificate gives termination under the ordinal measure of any CDR size. -/
theorem terminates (a : AdmittedBlock W) (size : CdrSize M.primitives) :
    OrdinalAdmission.Terminates a.block M (a.ordinalMeasure size) :=
  Proofs.Logic.ACL2.Recursive.Admitted.terminates a size

/-- Every member's defining equation is in the admitted world. -/
theorem equation_mem (a : AdmittedBlock W) {k : Nat} (f : a.block.members.Symbol k) :
    a.block.equation f ∈ a.world.presentation.equations :=
  a.block.equation_mem f

/-- The admitted model expands a model of the input world to a model of the admitted world. -/
theorem models (a : AdmittedBlock W) (size : CdrSize M.primitives) (hM : W.Models M) :
    a.world.Models (a.terminates size).model :=
  a.block.modelBy_models _ _ hM

theorem checked (a : AdmittedBlock W) (hW : W.Checked) : a.world.Checked :=
  Block.extendWorld_checked hW

/-- A checked book after the admitted block has a model whose reduct is the admitted model. -/
theorem book_expand (a : AdmittedBlock W) (book : Book a.world V) (size : CdrSize M.primitives)
    (hM : W.Models M) :
    ∃ N : Model V.signature, V.Models N ∧
      N.reduct book.extension.presentation.signature = (a.terminates size).model :=
  book.expand _ (a.models size hM)

end Silmaril.Logic.ACL2.Recursive.AdmittedBlock
