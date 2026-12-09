module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.KTree.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.KTree.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.KTreeExample

/-! # Regression: tests on a pure generator's result

One pure atom-valued generator `g`, inputs `a, b`, requests `s_l`.

- **Repeated generator results share a test answer**: `rep_equiv` (derivable:
  the inner `test(g(a))` below `test(g(a))` resolves to the outer branch), and
  `rep_one_iff` in both directions;
- **binding and testing a generator's result** is testing the key `g(a)`:
  `bound_equiv` (derivable, let beta on the pure call) and `bound_iff`;
- **labels below a generator test**, by `ktree_iff`: `keyed_iff`;
- **distinct symbolic keys are never identified**: `g(a)` against `g(b)`
  (`ga_gb_not`), against the slot `a` (`ga_a_not`), and against `g(g(a))`
  (`ga_gga_not`), each refuted by a test model that answers their codes
  differently.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestKTreeExample

open LocallyNameless (Equiv Refinement)
open Reply (Γ₀)
open PreTest (tTheory TEff)
open PreGenExample (Lv N)

local notation "T" => tTheory (G := Unit) (gsrc := fun _ => N)
  (gtrg := fun _ => PreProd.PTy.atom ()) (K := Bool) (P := fun _ => Lv) (src := fun _ => N)
  (trg := fun _ => N) (a₀ := ())
local notation "Ref" => Refinement TEff.pure Γ₀ (Ordered.caseTheory T) Δab

theorem rep_equiv (l : Lv) : Equiv TEff.pure Γ₀ Δab (rep l).term (one l).term N :=
  rep_equiv_proof l

theorem rep_one_iff (l l' : Lv) :
    (Ref (rep l).term (one l').term N ↔ l ≤ l') ∧ (Ref (one l).term (rep l').term N ↔ l ≤ l') :=
  rep_one_iff_proof l l'

theorem bound_equiv (l : Lv) : Equiv TEff.pure Γ₀ Δab (bound l) (one l).term N :=
  bound_equiv_proof l

theorem bound_iff (l l' : Lv) : Ref (bound l) (one l').term N ↔ l ≤ l' := bound_iff_proof l l'

theorem keyed_iff (l l' : Lv) : Ref (keyed ga l).term (keyed ga l').term N ↔ l ≤ l' :=
  keyed_iff_proof l l'

theorem ga_gb_not (l l' : Lv) : ¬ Ref (keyed ga l).term (keyed gb l').term N :=
  ga_gb_not_proof l l'

theorem ga_a_not (l l' : Lv) : ¬ Ref (keyed ga l).term (keyed va l').term N :=
  ga_a_not_proof l l'

theorem ga_gga_not (l l' : Lv) : ¬ Ref (keyed ga l).term (keyed gga l').term N :=
  ga_gga_not_proof l l'

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestKTreeExample
