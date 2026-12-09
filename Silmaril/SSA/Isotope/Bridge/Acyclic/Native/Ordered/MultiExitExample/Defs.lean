module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FiniteExit.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.KTree.NormExample.Defs

/-! # Written two-exit λSSA with two exits of the same payload type

The signature of `PreTestKTreeReqExample` (the test, requests `s_l : () → ()`),
input `a`, and the ordered exit list `[(), ()]` (`exits`):
  `twoExit l`  = `case test(a) of inl _ => br₀ s_l(a) | inr _ => br₁ a`
  `swapExit l` = `case test(a) of inl _ => br₁ s_l(a) | inr _ => br₀ a`
Both exits have payload type `()`; only their positions differ.
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.Native.MultiExitExample

open LetCase.Structural.Finite.Stop.PureAtom.PreGenExample (Lv N)
open LetCase.Structural.Finite.Stop.PureAtom.PreTestShapeReplyExample (Δa)
open LetCase.Structural.Finite.Stop.PureAtom.PreTestKTreeReqExample (Sig)
open LetCase.Structural.Finite.Stop.PureAtom.PreTestKTreeNormExample (s dTest)

set_option backward.isDefEq.respectTransparency false

/-- Two exits, both of payload type `()`. -/
abbrev exitTypes : Fin 2 → Ty Unit := fun _ => N

abbrev exits : LCtx (Ty Unit) := List.ofFn exitTypes

/-- `case test(a) of inl _ => br₀ s_l(a) | inr _ => br₁ a`. -/
abbrev twoExit (l : Lv) : FiniteExit Sig exits Δa :=
  .case (A := .unit) (B := .unit) ⟨_, dTest (.bv (ι := 0))⟩
    (.br (i := 0) rfl ⟨_, .op (f := s l) (.bv (ι := 1))⟩)
    (.br (i := 1) rfl ⟨_, .bv (ι := 1)⟩)

/-- The same branches with the two exits swapped. -/
abbrev swapExit (l : Lv) : FiniteExit Sig exits Δa :=
  .case (A := .unit) (B := .unit) ⟨_, dTest (.bv (ι := 0))⟩
    (.br (i := 1) rfl ⟨_, .op (f := s l) (.bv (ι := 1))⟩)
    (.br (i := 0) rfl ⟨_, .bv (ι := 1)⟩)

end Silmaril.Isotope.LambdaSSA.Acyclic.Native.MultiExitExample
