module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Cyclic.Exit.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Cyclic.Certified.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Graph.RegionValidity.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Cyclic.Exit

/-! # A reachable cycle and a zero-block exit are the same native region

`loopT` has one block and a reachable back edge; `exitT` has no blocks
(`cfgZero`) and exits `0` with `()` at once.

- `exitT_cert`: the compiled `exitT` is the packed residual `inl ()`, by one
  case reduction.
- `loopT_exitT_iterAbortEquiv`: the compiled programs are LetIter
  abort-equivalent (via `loopT_cert`, #7673).
- `loopT_exitT_regionValidity`: hence the two original `.cfg` regions have
  equal `denoteRegion` in every repaired-class model over `Ty α`. No
  `PureInhabited` hypothesis is needed, and `RegionTypingCoherent` holds in
  every such model (`RegionTypingCoherent.freeCodes`).
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.Cyclic

open LambdaSSA.Region (packedExitType)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] (pe : ε)

theorem exitT_cert :
    LetIter.LocallyNameless.Equiv pe (Ctx.nil : Ctx Empty (Ty α)) .nil (graphTm (exitT Φ) (noRows α))
      (Morphism.CaseIter.embed (residualTm (Φ := Φ))) (packedExitType (List.ofFn (exitTypes α))) :=
  exitT_cert_proof pe

theorem loopT_exitT_iterAbortEquiv :
    LetIter.LocallyNameless.AbortEquiv pe (Ctx.nil : Ctx Empty (Ty α)) .nil (graphTm (loopT Φ) (rowTypes α))
      (graphTm (exitT Φ) (noRows α)) (packedExitType (List.ofFn (exitTypes α))) :=
  loopT_exitT_iterAbortEquiv_proof pe

/-- The original cyclic region of `loopT` and the zero-block region of
`exitT` have equal `denoteRegion` in every repaired-class model. -/
theorem loopT_exitT_regionValidity :
    RepairedRegionValidity pe (loopWitness (α := α) (Φ := Φ)).typed.erase
      (exitWitness (α := α) (Φ := Φ)).typed.erase :=
  (loopWitness.regionValidity_iff_iterAbortEquiv pe exitWitness _ _).2 (loopT_exitT_iterAbortEquiv pe)

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.Cyclic
