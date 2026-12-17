module

public import Silmaril.SSA.LoopObservation.Defs
import Silmaril.Proofs.SSA.LoopObservation.Domain

/-! # Necessary observation tests for Krishnaswami's loop simulation
See `docs/ssa/ssa-v2/comparisons/loop-retraction.md`. -/

public section

namespace SSA.LoopRetraction.Observation

open Designated Designated.Ref SepAlg
open scoped ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes}
  {I : Interpretation A B W} {T : ThrModel I N}
  {Γ : Ctx S} {ξ : Comp Γ} {l k m : S.LTy} {P : S.CTy}
  {E : CEffAlg T} {Ax : CAx T} {Sg : Specified.Ref.OpSpecs T} {j : CJudg T E}

/-- For this test every prefix sees the first round of the inserted loop. -/
theorem first_round (h : CTm T Γ ξ m P) (s : CTm T Γ ξ l (.lab k))
    (t : CTm T Γ ξ (.prod k m) (.lab m)) (γ : I.env Γ) (a : Arg I P) (w : W) :
    Admits (h.ssubst (.fix s t)) γ a w ↔ Admits (h.ssubst t) γ a w :=
  Proofs.first_round h s t γ a w

/-- Every historical derivation passes the test. This includes both sides
of equations even when the rule does not check both typings. -/
theorem necessary (d : Lockset.Ref.CDer Sg E Ax j) : Bound j :=
  Proofs.necessary d

/-- The inclusion of revised laws in the historical table preserves the
judgment, specifications, effects and user axioms. -/
theorem necessaryRun (d : RunOrder.Ref.CDer Sg E Ax j) : Bound j :=
  necessary d.toHistorical

end SSA.LoopRetraction.Observation
