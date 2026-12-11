module

public import Silmaril.Logic.Lem.Library.Word.Configuration.Thms

/-! # Simultaneous widths for interpreter-only Standard link checks

No external implementation is provided. The linker can install the
polymorphic word operations without evaluating finite cardinalities.
To run closed word claims, first specialize each width with a proof
from the selected interpretation, as in `Word.Observations`.
-/

namespace Silmaril.Logic.Lem.Tests.Words
open Library.Word

@[extern "lem_test_no_dimindex_evaluator"]
private def lengthOf (a : HOL.Pointed) : Nat := dimindex.width a

private def lengths : Profile := ⟨lengthOf, dimindex.positive, fun _ => true, dimindex.size⟩

public def release : Configuration := ⟨lengths, widths, Configuration.valid_release⟩

public theorem release_eq : release = Configuration.release := by
  unfold release Configuration.release lengths lengthOf
  rfl

end Silmaril.Logic.Lem.Tests.Words
