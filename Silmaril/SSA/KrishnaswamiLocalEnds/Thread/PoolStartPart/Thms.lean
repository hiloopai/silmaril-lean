module

public import Silmaril.SSA.KrishnaswamiFixUnifRuns.Thread.PoolValidStart.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolFrameRun.Thms
import Silmaril.Proofs.SSA.KrishnaswamiLocalEnds.Thread.PoolStartPart

/-!
[**Neel Krishnaswami**](../../../../../NOTICES/KrishnaswamiSSA/README.md), *SSA-v2*,
`lean/SSA/SC/Thread/PoolStartPart.lean` at `f103e7f4d8610c940e6caaf04c34d377ca9d05e1`.
See the [local termination guide](../../../../../docs/ssa/ssa-v2/krishnaswami-local-ends.md).
-/

public section

universe u

namespace SSA.Vf103e7f4

open _root_.SSA.Pool
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace SC.Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {sem : Fml → Set (Part 𝔸 W Fml)} {D : Finset 𝔸} {p : Part 𝔸 W Fml}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] in
/-- A subpart of a part with a fitting start has one. Move the complement
to the quiet environment and enlarge the reservation for the new start. -/
theorem HasStart.of_join {pc pp : Part 𝔸 W Fml} (h : HasStart S X sem D p) (hj : Join pc pp p) :
    HasStart S X sem D pc :=
  Proofs.SC.Pool.HasStart.of_join h hj

end SC.Pool
end SSA.Vf103e7f4
