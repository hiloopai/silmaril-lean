module

import Silmaril.SSA.KrishnaswamiFixUnifRuns.Conc.EqUnifRuns.Thms
meta import Lean.Elab.Command

/-!
# Client for Neel Krishnaswami’s loop support lemma at 49fd2e6a

Silmaril, 17 December 2026. This import must suffice without the pool instance.
-/

open Lean in
run_cmd do
  let env ← getEnv
  let n := ``SSA.Ref.supports_dagger_of
  unless n == ``SSA.Designated.Ref.supports_dagger_of do throwError "Wrong designated alias"
  let some idx := env.getModuleIdxFor? n | throwError "Missing {n}"
  unless env.header.moduleNames[idx.toNat]! ==
      `Silmaril.SSA.KrishnaswamiFixUnifRuns.Conc.EqUnifRuns.Thms do
    throwError "Wrong owner for {n}"
  if (env.getModuleIdx? `Silmaril.SSA.KrishnaswamiFixUnifRuns.Thread.PoolUnifEqRuns.Thms).isSome then
    throwError "The small header depends on the pool uniformity instance"

namespace SSA.Designated.Ref

open Nom SepAlg
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg 𝔸 W] {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}

-- At an entry with no fitting start, support suffices for arbitrary return and stop posts.
example {X Y : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y] {sc D : Finset 𝔸}
    {c : X → T.Tr (Y ⊕ X)} (hc : FunSupports (↑sc : Set 𝔸) c) (hsc : sc ⊆ D)
    {x : X} (hx : Supports (↑D : Set 𝔸) (Tree.ret x : T.Tr X))
    {Q : Finset 𝔸 → Set (Y × Part 𝔸 W T.Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W T.Fml)}
    {p : Part 𝔸 W T.Fml} (hst : ¬ Pool.HasStart I.sig Y T.sem D p) :
    Pool.ValidRuns I.Mt T.sem Q Sp D (Tree.dagger c x) p :=
  Pool.ValidRuns.of_not_hasStart hst (SSA.Ref.supports_dagger_of hc hsc hx)

end SSA.Designated.Ref
