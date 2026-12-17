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

/-- Every admissible exit of the observed sender contains inputs on
which the two handlers disagree, even semantically. -/
theorem incompatible (K : LTyR (model N) [Addr] (.arr Coarse.Data))
    (dt : Proven (.lab .part K (observed N) (entry N))) :
    ¬ AgreeLab (constant N) .stoup K :=
  Proofs.incompatible K dt

/-- No refinement or grade makes both operand comparisons derivable.
Allow unrestricted proofs on both legs. -/
theorem no_interface (K L : LTyR (model N) [Addr] (.arr Coarse.Data)) :
    ¬ (Proven (.eqLab L (constant N) .stoup K) ∧
      Proven (.eqLab K (observed N) (direct N) (entry N))) :=
  fun h => Proofs.no_interface K L h.1 h.2

end SSA.LabelCuts.Observation
