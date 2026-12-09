module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.PureReplay.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.Replay.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.Native.PureReplay.Example

/-! # Regression: native pure β shares a generator result and prunes a repeated test

Independent native derivations on written structured λSSA
(`PureReplayExample.Defs`), at the guarded single-exit renderings
(`Code.guardedSSA 0`), at `TEff.pure`:

- **`share_replay`**: `shareLet m ≡ shareRecompute m` in `PureReplayEqv`. One
  native pure β step substitutes the bound `g(a)` into the request
  continuation `let y = s_m(x) in br (x, y)`. The generator result is used
  before and after the request.
- **`prune_replay`**: `pruneTwice m ≡ pruneOnce m` in `PureReplayEqv`. The test
  of `g(a)` after the request `s_m(a)` is pruned to the branch selected by the
  same test before it. The steps are pure β backwards (naming
  `t = test(g(a))`), case extensionality on `t` (`caseValue`), `caseInl` /
  `caseInr` and `letValue` in each arm, then pure β. Every step is a native
  λSSA rewrite; no LetCase equation is replayed.
- `share_codeLe`, `prune_codeLe`: native ordered replay (`CodeLe`) in both
  directions;
- **`share_valid`**, **`prune_valid`**: native ordered validity of the written
  endpoints in both directions (`CodeLe.sound`). By `PureReplayEqv.sound`, the
  region denotations also agree in every coherent model whose pure
  instructions are value maps.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.Native.PureReplayExample

open LetCase.Structural.Finite.Stop.PureAtom.PreGenExample (Lv N)
open LetCase.Structural.Finite.Stop.PureAtom.PreTest (TEff tTheory)
open LetCase.Structural.Finite.Stop.PureAtom.PreTestShapeReplyExample (Δa rtrg)

local notation "R" => LetCase.Ordered.embedTheory (tTheory (G := Unit)
  (gsrc := fun _ => N) (gtrg := fun _ => LetCase.Structural.Finite.Stop.PureAtom.PreProd.PTy.atom ())
  (K := Bool) (P := fun _ => Lv) (src := fun _ => N) (trg := rtrg) (a₀ := ()))
local notation "Valid" => Morphism.SSAIter.OrderedRegionValidity TEff.pure R (L := fun _ : Fin 1 => N)
local notation "Valid₂" =>
  Morphism.SSAIter.OrderedRegionValidity TEff.pure R (L := fun _ : Fin 1 => Ty.product N N)

/-- **Sharing a generator result across a request**, by one native pure β step. -/
theorem share_replay (m : Lv) :
    PureReplayEqv TEff.pure Δa.toList ((shareLet m).guardedSSA 0) ((shareRecompute m).guardedSSA 0)
      [.product N N] :=
  share_replay_proof m

/-- **Pruning a repeated test across a request**, by native pure β, case
extensionality and case selection. -/
theorem prune_replay (m : Lv) :
    PureReplayEqv TEff.pure Δa.toList ((pruneTwice m).guardedSSA 0) ((pruneOnce m).guardedSSA 0) [N] :=
  prune_replay_proof m

theorem share_codeLe (m : Lv) :
    CodeLe (shareLet m) (shareRecompute m) ∧ CodeLe (shareRecompute m) (shareLet m) :=
  ⟨.replay (share_replay m), .replay (share_replay m).symm⟩

theorem prune_codeLe (m : Lv) :
    CodeLe (pruneTwice m) (pruneOnce m) ∧ CodeLe (pruneOnce m) (pruneTwice m) :=
  ⟨.replay (prune_replay m), .replay (prune_replay m).symm⟩

/-- Native ordered validity of the sharing, both ways. -/
theorem share_valid (m : Lv) :
    Valid₂ (shareLet m).endpoint.typed (shareRecompute m).endpoint.typed ∧
      Valid₂ (shareRecompute m).endpoint.typed (shareLet m).endpoint.typed :=
  ⟨(share_codeLe m).1.sound, (share_codeLe m).2.sound⟩

/-- Native ordered validity of the pruning, both ways. -/
theorem prune_valid (m : Lv) :
    Valid (pruneTwice m).endpoint.typed (pruneOnce m).endpoint.typed ∧
      Valid (pruneOnce m).endpoint.typed (pruneTwice m).endpoint.typed :=
  ⟨(prune_codeLe m).1.sound, (prune_codeLe m).2.sound⟩

end Silmaril.Isotope.LambdaSSA.Acyclic.Native.PureReplayExample
