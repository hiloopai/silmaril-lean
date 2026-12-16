module

public import Silmaril.SSA.Refinement.RunBind.Thms
public import Silmaril.SSA.Refinement.RunValidityBridge.Contracts
import Silmaril.Proofs.SSA.Refinement.RunBind.Calculus

/-! # Sequencing in Neel Krishnaswami's indexed concurrent calculus

These laws supply the premise of `Ref.SafeRel.ValidReg.slet` and
`Ref.SafeRel.ValidLab.slet` when **both** typings are valid on runs.
See `docs/ssa/ssa-v2/comparisons/run-bind.md`. -/

public section

namespace SSA.Refinement.RunBind

open Ref RunValidity
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {W : Type} [NomSepAlg A W]
  {I : ModelD16 A S W} {T : ThrModelD16 I}

/-- The source interpretation tests the principal's stop post at a live stop node. -/
theorem live_seq (hw : NomSepAlg.W1 A W) (hm : ∀ a, I.Mt.PersAct a)
    (he : I.Mt.Equivariant) (hi : I.Mt.NoInvent) : (Bridge.livePart T).Seq :=
  Proofs.live_seq hw hm he hi

/-- The same sequencing law for partial triples that test actual stop events. -/
theorem seq (hw : NomSepAlg.W1 A W) (hm : ∀ a, I.Mt.PersAct a)
    (he : I.Mt.Equivariant) (hi : I.Mt.NoInvent) : (runPart T).Seq := by
  rw [← Bridge.part_eq]
  exact live_seq hw hm he hi

end SSA.Refinement.RunBind
