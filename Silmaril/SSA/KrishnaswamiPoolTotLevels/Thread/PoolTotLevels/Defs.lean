module

public import Silmaril.SSA.KrishnaswamiLawRuns.Thread.PoolLawRuns.Thms
public import Silmaril.SSA.KrishnaswamiBindRuns.Thread.PoolLeRCongRuns.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolUnbridgeNode.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PartsTot.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolTotLevels.lean
   Revision 95e9c8ce9ffb4a0ef2b90529e09df2e79f50fad2. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA.SC.Pool

open _root_.SSA.Pool
open Nom SepAlg Machine
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
  {p : Part 𝔸 W Fml} {lvl : Fml → ℕ} {ℓ₁ ℓ₂ : 𝔸} {R₁ R₂ : Fml}

/-- Take the two locks in order, release in reverse order, then continue with `r`. -/
noncomputable abbrev ar2 (ℓ₁ ℓ₂ : 𝔸) (r : Tree (thrSigF 𝔸 Fml S).R X) :
    Tree (thrSigF 𝔸 Fml S).R X :=
  acquireN ℓ₁ (acquireN ℓ₂ (releaseN ℓ₂ (releaseN ℓ₁ r)))

/-- Overwrite the indicated lock cell by a whole held cell, keeping all other components. -/
def heldAt (p : Part 𝔸 W Fml) (ℓ : 𝔸) (R : Fml) : Part 𝔸 W Fml :=
  (p.1, p.2.1, p.2.2.1.insert ℓ (LCell.full true R), p.2.2.2)

end SSA.SC.Pool
