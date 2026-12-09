module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.MultiExitExample.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.MultiExit.Thms
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.KTree.ReqExample.Thms

/-! # Proofs: written two-exit λSSA with two exits of the same payload type -/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.Native.MultiExitExample

open LetCase.Structural.Finite.Stop.PureAtom.PreGenExample (Lv N)
open LetCase.Structural.Finite.Stop.PureAtom.PreTestShapeReplyExample (Δa)
open LetCase.Structural.Finite.Stop.PureAtom.PreTestKTreeReqExample
  (exitT exitS exitT_label_not exitT_exitS_not)

set_option backward.isDefEq.respectTransparency false

theorem twoExit_encode_proof (l : Lv) : (twoExit l).encode.toLetCase.1 = exitT l := rfl

theorem swapExit_encode_proof (l : Lv) : (swapExit l).encode.toLetCase.1 = exitS l := rfl

/-- The label law on the live exit's request, natively: one operand step in
the packed encoding (under the exit-`0` tag), carried back to the actual
two-exit regions by the native pack/unpack round trip. -/
theorem twoExit_native_proof {l l' : Lv} (h : l ≤ l') :
    ExitLe Δa exits (twoExit l).toSSA (twoExit l').toSSA :=
  FiniteExit.exitLe_of_codeLe (CodeLe.case (.refl _) (CodeLe.br (.inl (.label _ h))) (.refl _))

theorem twoExit_not_proof : ¬ ExitLe Δa exits (twoExit .hi).toSSA (twoExit .lo).toSSA := by
  rw [FiniteExit.exitLe_iff_refine, twoExit_encode_proof, twoExit_encode_proof]
  exact exitT_label_not

theorem twoExit_swap_not_proof (l l' : Lv) : ¬ ExitLe Δa exits (twoExit l).toSSA (swapExit l').toSSA := by
  rw [FiniteExit.exitLe_iff_refine, twoExit_encode_proof, swapExit_encode_proof]
  exact exitT_exitS_not l l'

end Silmaril.Isotope.LambdaSSA.Acyclic.Native.MultiExitExample
