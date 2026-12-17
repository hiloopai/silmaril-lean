module

public import Silmaril.SSA.KrishnaswamiOpSpecs.Thread.PoolLeRFrame.Thms
public import Silmaril.SSA.KrishnaswamiPoolLaws.Thread.PoolValidFrame.Thms

/-!
**Neel Krishnaswami**, *ssa-v2*, `lean/SSA/SC/Thread/PoolLeRFrameRuns.lean`
at `8126df13fd7b8f69cf597de1799b8d776816a75c` (17 December 2026).
Silmaril module and namespace adaptation. See `NOTICES/KrishnaswamiSSA`
and `docs/ssa/ssa-v2/comparisons/frame-8126df13.md`.
-/

@[expose] public section

universe u

namespace SSA.Pool.Frame8126df13

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

/-- Relate pools with the frame on the principal and on the observer, using run soundness. -/
abbrev FrRelR (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : Env 𝔸 W Fml X)
    (t : 𝔸) (f : Part 𝔸 W Fml) :
    Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q →
      Finset 𝔸 × Cfg 𝔸 S W Fml X × (E.Q × Option (Part 𝔸 W Fml)) → Prop :=
  FrRelOf E t f fun D σ x _ _ => FrSound M sem E t f D σ x

end SSA.Pool.Frame8126df13

namespace SSA.SC.Pool
export _root_.SSA.Pool.Frame8126df13 (FrRelR)
end SSA.SC.Pool
