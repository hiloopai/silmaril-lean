module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.WrittenExample.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.Replay.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.Example.Defs
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.Native.Ordered.WrittenExample

/-! # Regression: completeness at written endpoints with a different layout

`codeW l m` (`WrittenExample.Defs`) is written with region lets and a compound
returned operand; `OrderedExample.codeT l m` is the same program written with
joins. Both compile to `PreTestKTreeNormExample.t l m`.

- `codeW_layout`: the written guarded embedding of `codeW` is **not** the
  guarded reification of its compiled term, so the native round trip
  (`CodeLe.roundTrip`) is used;
- **`codeW_codeLe_iff`**: `CodeLe (codeW l m) (codeW l' m')` holds exactly when
  the labels are ordered;
- **`codeW_codeT_iff`** / `codeT_codeW_iff`: across the two layouts, the same;
- **`codeW_codeT_native`**: a native derivation from `codeW lo lo` to
  `codeT hi hi`, obtained from the generic completeness theorem
  (`CodeLe.iff_refine`: round trip, `CodeLe.of_refinement`, round trip back);
- **`codeW_valid_iff`**: native ordered validity of the outward single-exit
  endpoints, exactly the same (`CodeLe.iff_valid`);
- **`codeW_codeWA_not`** / `codeW_codeWA_valid_not`: testing `g(a)` instead of
  `g(y)` after the reply is neither natively derivable nor natively valid,
  for any labels.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.Native.WrittenExample

open LetCase.Structural.Finite.Stop.PureAtom.PreGenExample (Lv N)
open LetCase.Structural.Finite.Stop.PureAtom.PreTest (TEff tTheory)
open LetCase.Structural.Finite.Stop.PureAtom.PreTestShapeReplyExample (rtrg)
open LetCase.Structural.Finite.Stop.PureAtom.PreTestKTreeNormExample (t tA)
open OrderedExample (codeT)

local notation "R" => LetCase.Ordered.embedTheory (tTheory (G := Unit)
  (gsrc := fun _ => N) (gtrg := fun _ => LetCase.Structural.Finite.Stop.PureAtom.PreProd.PTy.atom ())
  (K := Bool) (P := fun _ => Lv) (src := fun _ => N) (trg := rtrg) (a₀ := ()))
local notation "Valid" => Morphism.SSAIter.OrderedRegionValidity TEff.pure R (L := fun _ : Fin 1 => N)

theorem codeW_compile (l m : Lv) : (codeW l m).toLetCase.1 = t l m := codeW_compile_proof l m

theorem codeWA_compile (l m : Lv) : (codeWA l m).toLetCase.1 = tA l m := codeWA_compile_proof l m

theorem codeW_layout (l m : Lv) :
    (codeW l m).guardedSSA 0 ≠ (Code.ofLetCase (codeW l m).toLetCase.2).guardedSSA 0 :=
  codeW_layout_proof l m

theorem codeW_codeLe_iff (l l' m m' : Lv) :
    CodeLe (codeW l m) (codeW l' m') ↔ l ≤ l' ∧ m ≤ m' :=
  codeW_codeLe_iff_proof l l' m m'

theorem codeW_codeT_iff (l l' m m' : Lv) :
    CodeLe (codeW l m) (codeT l' m') ↔ l ≤ l' ∧ m ≤ m' :=
  codeW_codeT_iff_proof l l' m m'

theorem codeT_codeW_iff (l l' m m' : Lv) :
    CodeLe (codeT l m) (codeW l' m') ↔ l ≤ l' ∧ m ≤ m' :=
  codeT_codeW_iff_proof l l' m m'

/-- **A native derivation across layouts, from generic completeness.** -/
theorem codeW_codeT_native : CodeLe (codeW .lo .lo) (codeT .hi .hi) :=
  (codeW_codeT_iff _ _ _ _).mpr ⟨rfl, rfl⟩

theorem codeW_valid_iff (l l' m m' : Lv) :
    Valid (codeW l m).endpoint.typed (codeW l' m').endpoint.typed ↔ l ≤ l' ∧ m ≤ m' :=
  (CodeLe.iff_valid _ _).symm.trans (codeW_codeLe_iff l l' m m')

theorem codeW_codeWA_not (l m l' m' : Lv) : ¬ CodeLe (codeW l m) (codeWA l' m') :=
  codeW_codeWA_not_proof l m l' m'

theorem codeW_codeWA_valid_not (l m l' m' : Lv) :
    ¬ Valid (codeW l m).endpoint.typed (codeWA l' m').endpoint.typed :=
  fun h => codeW_codeWA_not l m l' m' ((CodeLe.iff_valid _ _).mpr h)

end Silmaril.Isotope.LambdaSSA.Acyclic.Native.WrittenExample
