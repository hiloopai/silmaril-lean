module

public import Silmaril.SSA.LocalDivergence.Runs.Uniformity.Defs
import Silmaril.Proofs.SSA.LocalDivergence.Runs.Uniformity

/-! Restricting a square to fitting starts in Neel Krishnaswami’s pool model. -/

public section

namespace SSA.Designated.Ref.RunLimit

open _root_.SSA.Ref _root_.SSA.Designated.SC
open Nom Pool SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {B : S.BaseDes} {N : S.ThrDes}
  {W : Type} [NomSepAlg 𝔸 W] {I : Model 𝔸 B W} {T : ThrModel I.toInterpretation N}
  {X Y Z : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

variable (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
  (hw : NomSepAlg.W1 𝔸 W) (hl : ∀ a, I.mach.LocalAct a)
  {Q : Set (Y × Part 𝔸 W T.Fml)} {J : Set (X × Part 𝔸 W T.Fml)}
  {J' : Set (Z × Part 𝔸 W T.Fml)} {sc D : Finset 𝔸}
  {c : X → T.Tr (Y ⊕ X)} {c' : Z → T.Tr (Y ⊕ Z)} {τ : X → Z}
  {x : X} {p : Part 𝔸 W T.Fml}

include he hi hw hl in
/-- Recover the run square on invariant elements whose part has a
fitting start. The original square needs no global start hypothesis. -/
theorem Square.onStarts (h : Square (EqSemRuns.pool T he hi hw hl) Q J J' sc c c' τ) :
    Pool.UniformSwap.Contact.RunSquare I.Mt T.sem
      {u | u ∈ J ∧ HasStart I.sig X T.sem ∅ u.2}
      (Machine.namesPost {u | u ∈ J' ∧ HasStart I.sig Z T.sem ∅ u.2}) sc c c' τ :=
  Proofs.restrict_square he hi hw hl h

end SSA.Designated.Ref.RunLimit
