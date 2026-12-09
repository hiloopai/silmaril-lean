module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.PairExample.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.Replay.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.Native.Ordered.PairExample

/-! # Regression: strict request refinement in a pair's second component

`codeP l m = br (s_m(a), s_l(a))`: the first component is the request
`s_m(a)`, the second the compared request `s_l(a)`.

- **`pair_codeLe_second`**: `l ≤ l'` gives `CodeLe (codeP l m) (codeP l' m)`
  by a direct native derivation: the label law on the second component
  (`CodeLe.of_label`) under the second-component pair congruence
  (`CodeLe.of_pair_right`). The latter replays the second component under the
  first binder of the left-to-right A-normal form by typed renaming;
- `pair_refine_iff`: compiled refinement is exactly `m ≤ m' ∧ l ≤ l'` (two
  request prefixes, `prefix_iff`);
- **`pair_codeLe_iff`** / **`pair_valid_iff`**: native ordered replay and
  native ordered validity are exactly `m ≤ m' ∧ l ≤ l'`
  (`CodeLe.ofLetCase_iff`, `CodeLe.ofLetCase_iff_valid`);
- **`pair_strict`**: `lo < hi` in the second component is natively derivable
  (and valid) one way only.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.Native.PairExample

open LetCase.LocallyNameless (Refinement)
open LetCase.Structural.Reply (Γ₀)
open LetCase.Structural.Finite.Stop.PureAtom.PreGenExample (Lv N)
open LetCase.Structural.Finite.Stop.PureAtom.PreTestShapeReplyExample (Δa rtrg)
open LetCase.Structural.Finite.Stop.PureAtom.PreTestKTreeNormExample (s)
open LetCase.Structural.Finite.Stop.PureAtom.PreTest (TEff tTheory)

local notation "Q" => LetCase.Ordered.caseTheory (tTheory (G := Unit)
  (gsrc := fun _ => N) (gtrg := fun _ => LetCase.Structural.Finite.Stop.PureAtom.PreProd.PTy.atom ())
  (K := Bool) (P := fun _ => Lv) (src := fun _ => N) (trg := rtrg) (a₀ := ()))
local notation "R" => LetCase.Ordered.embedTheory (tTheory (G := Unit)
  (gsrc := fun _ => N) (gtrg := fun _ => LetCase.Structural.Finite.Stop.PureAtom.PreProd.PTy.atom ())
  (K := Bool) (P := fun _ => Lv) (src := fun _ => N) (trg := rtrg) (a₀ := ()))
local notation "Valid" =>
  Morphism.SSAIter.OrderedRegionValidity TEff.pure R (L := fun _ : Fin 1 => Ty.product N N)

/-- **The second component's label law, natively**, under the first component's request. -/
theorem pair_codeLe_second (m : Lv) {l l' : Lv} (h : l ≤ l') : CodeLe (codeP l m) (codeP l' m) :=
  CodeLe.of_pair_right (β := Δa) (.op (f := s m) (.bv (β := Δa) (ι := 0)))
    (.op (f := s l) (.bv (β := Δa) (ι := 0))) (.op (f := s l') (.bv (β := Δa) (ι := 0)))
    (CodeLe.of_label h _ _)

theorem pair_refine_iff (l l' m m' : Lv) :
    Refinement TEff.pure Γ₀ Q Δa (pairT l m) (pairT l' m') (.product N N) ↔ m ≤ m' ∧ l ≤ l' :=
  pair_refine_iff_proof l l' m m'

theorem pair_codeLe_iff (l l' m m' : Lv) : CodeLe (codeP l m) (codeP l' m') ↔ m ≤ m' ∧ l ≤ l' :=
  (CodeLe.ofLetCase_iff (dPair l m) (dPair l' m')).trans (pair_refine_iff l l' m m')

theorem pair_valid_iff (l l' m m' : Lv) :
    Valid (codeP l m).endpoint.typed (codeP l' m').endpoint.typed ↔ m ≤ m' ∧ l ≤ l' :=
  (CodeLe.ofLetCase_iff_valid (dPair l m) (dPair l' m')).symm.trans (pair_codeLe_iff l l' m m')

/-- **Strict request refinement in the second component**, natively derivable
and valid one way only. -/
theorem pair_strict (m : Lv) :
    (CodeLe (codeP .lo m) (codeP .hi m) ∧ ¬ CodeLe (codeP .hi m) (codeP .lo m)) ∧
      (Valid (codeP .lo m).endpoint.typed (codeP .hi m).endpoint.typed ∧
        ¬ Valid (codeP .hi m).endpoint.typed (codeP .lo m).endpoint.typed) := by
  refine ⟨⟨pair_codeLe_second m rfl, fun h => ?_⟩,
    ⟨(pair_valid_iff _ _ _ _).mpr ⟨le_rfl, rfl⟩, fun h => ?_⟩⟩
  · exact Bool.false_ne_true ((pair_codeLe_iff _ _ _ _).mp h).2
  · exact Bool.false_ne_true ((pair_valid_iff _ _ _ _).mp h).2

end Silmaril.Isotope.LambdaSSA.Acyclic.Native.PairExample
