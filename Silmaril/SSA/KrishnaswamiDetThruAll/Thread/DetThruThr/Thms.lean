module

public import Silmaril.SSA.KrishnaswamiDetThruAll.Thread.DetThruOrder.Thms
public import Silmaril.SSA.KrishnaswamiDetThru.Thread.DetThruThr.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDetThruAll.Thread.DetThruThr

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/DetThruThr.lean
   Revision b0560279ae0041ad8f793478473b08c933f2d774. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.Vb0560279

open Nom SepAlg
open scoped Pointwise ProdAlg

namespace SC.Pool

open _root_.SSA.Pool
open SSA.V54a6cc9d.SC.Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {E : SSA.Pool.Env 𝔸 W Fml X}

/-- (T1) A supported deterministic base tree has revised replay given locality and progress. -/
theorem DetThru.thrF (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hL : ∀ a, M.LocalAct a) (hnb : ∀ a w, M.step a w ≠ some ∅)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸} {c₀ : Tree S.R X} {p : Part 𝔸 W Fml}
    (hs : Supports (↑D : Set 𝔸) c₀) (hd : M.Det c₀ {p.1}) :
    DetThru M sem D (Tree.thrF c₀) p :=
  Proofs.SC.Pool.DetThru.thrF hW hE hI hL hnb hsem hs hd

end SC.Pool

end SSA.Vb0560279
