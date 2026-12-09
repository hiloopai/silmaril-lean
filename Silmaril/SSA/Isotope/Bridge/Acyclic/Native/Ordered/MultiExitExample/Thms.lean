module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.MultiExitExample.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.MultiExit.Thms
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.KTree.ReqExample.Defs
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.Native.Ordered.MultiExitExample

/-! # Regression: two exits of the same payload type at a written two-exit endpoint

`twoExit l = case test(a) of inl _ => br₀ s_l(a) | inr _ => br₁ a` at the exit
list `[(), ()]`, and `swapExit l` with the exits swapped
(`MultiExitExample.Defs`).

- **`twoExit_native`**: `l ≤ l'` gives native ordered replay `ExitLe` between
  the actual two-exit regions. It is one native operand step on the live
  exit's request, under the exit-`0` tag of the packed encoding, carried by
  the native pack/unpack round trip;
- **`twoExit_strict`**: `lo < hi` on the live exit is natively derivable and
  natively valid one way only;
- **`twoExit_swap_not`** / `twoExit_swap_valid_not`: swapping the two exits of
  equal payload type is neither natively derivable nor natively valid, for
  any labels; the packed tags keep the exit positions apart;
- `twoExit_encode`, `swapExit_encode`: the packed encodings compile to
  `PreTestKTreeReqExample.exitT` and `exitS`.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.Native.MultiExitExample

open LetCase.Structural.Finite.Stop.PureAtom.PreGenExample (Lv N)
open LetCase.Structural.Finite.Stop.PureAtom.PreTest (TEff tTheory)
open LetCase.Structural.Finite.Stop.PureAtom.PreTestShapeReplyExample (Δa rtrg)
open LetCase.Structural.Finite.Stop.PureAtom.PreTestKTreeReqExample (exitT exitS)

local notation "R" => LetCase.Ordered.embedTheory (tTheory (G := Unit)
  (gsrc := fun _ => N) (gtrg := fun _ => LetCase.Structural.Finite.Stop.PureAtom.PreProd.PTy.atom ())
  (K := Bool) (P := fun _ => Lv) (src := fun _ => N) (trg := rtrg) (a₀ := ()))
local notation "Valid" => Morphism.SSAIter.OrderedRegionValidity TEff.pure R

theorem twoExit_encode (l : Lv) : (twoExit l).encode.toLetCase.1 = exitT l := twoExit_encode_proof l

theorem swapExit_encode (l : Lv) : (swapExit l).encode.toLetCase.1 = exitS l := swapExit_encode_proof l

/-- **The live exit's label law, natively at the two-exit endpoint.** -/
theorem twoExit_native {l l' : Lv} (h : l ≤ l') : ExitLe Δa exits (twoExit l).toSSA (twoExit l').toSSA :=
  twoExit_native_proof h

/-- **Strict request refinement in a live exit**, natively derivable and valid
one way only. -/
theorem twoExit_strict :
    (ExitLe Δa exits (twoExit .lo).toSSA (twoExit .hi).toSSA ∧
        ¬ ExitLe Δa exits (twoExit .hi).toSSA (twoExit .lo).toSSA) ∧
      (Valid (twoExit .lo).toSSA_hasType (twoExit .hi).toSSA_hasType ∧
        ¬ Valid (twoExit .hi).toSSA_hasType (twoExit .lo).toSSA_hasType) :=
  ⟨⟨twoExit_native rfl, twoExit_not_proof⟩,
    ⟨(twoExit_native rfl).sound _ _,
      fun h => twoExit_not_proof ((FiniteExit.exitLe_iff_valid _ _).mpr h)⟩⟩

/-- **Swapping two exits of the same payload type is rejected.** -/
theorem twoExit_swap_not (l l' : Lv) : ¬ ExitLe Δa exits (twoExit l).toSSA (swapExit l').toSSA :=
  twoExit_swap_not_proof l l'

theorem twoExit_swap_valid_not (l l' : Lv) :
    ¬ Valid (twoExit l).toSSA_hasType (swapExit l').toSSA_hasType :=
  fun h => twoExit_swap_not l l' ((FiniteExit.exitLe_iff_valid _ _).mpr h)

end Silmaril.Isotope.LambdaSSA.Acyclic.Native.MultiExitExample
