module

public import Silmaril.SSA.LabelCuts.Observation.Defs
public import Silmaril.SSA.LabelCuts.Thms
import Silmaril.Proofs.SSA.LabelCuts.Observation

/-! # Failure of compression to one stoup congruence

The equation itself is derivable. The obstruction is to moving
transitivity inside both operands at one common interface.
-/

public section
namespace SSA.LabelCuts.Observation
open Ref SSA.Std BasePreservation Escape

variable (N : Type) [DecidableEq N] [Infinite N]

/-- Compare bodies at the broad interface and handlers at the precise one. -/
theorem chain : Chain .bind Proven (exit N) (entry N) (constant N) (observed N) .stoup (direct N) :=
  Proofs.chain

/-- The composite equation has a finite proof in the original rules. -/
theorem equation :
    Proven (.eqLab (exit N) (.slet (constant N) (observed N)) (.slet .stoup (direct N)) (entry N)) :=
  (chain N).derive (fun _ d => d)

/-- No refinement or grade makes both operand comparisons derivable.
Allow unrestricted proofs on both legs. -/
theorem no_interface (K : LTyR (model N) [Addr] (.arr Coarse.Data)) :
    ¬ (Proven (.eqLab (exit N) (constant N) .stoup K) ∧
      Proven (.eqLab K (observed N) (direct N) (entry N))) :=
  fun h => Proofs.no_interface K h.1 h.2

end SSA.LabelCuts.Observation
