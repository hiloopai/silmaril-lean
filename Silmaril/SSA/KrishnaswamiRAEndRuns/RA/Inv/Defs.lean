module

public import Silmaril.SSA.KrishnaswamiB387.RA.Inv.Thms
public import Silmaril.SSA.KrishnaswamiClosedRuns.Thread.PoolClosed5.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Inv.lean
   Revision ccc6d3b1faa9648dbc227b94780c371d2d76cc27. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA

open Nom SepAlg
open scoped Pointwise ProdAlg

namespace RAV

open _root_.SSA.Pool _root_.SSA.SC.Pool

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{0}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {Mem : Type} [NomSepAlg 𝔸 Mem]
  {W : Type} [NomSepAlg 𝔸 W] {M : Machine 𝔸 S W}
variable {Fml : Type} [Nominal 𝔸 Fml] {X : Type} [Nominal 𝔸 X]
  {sem : Fml → Set (Part 𝔸 W Fml)} {t₀ : 𝔸} {g : Part 𝔸 W Fml} {D : Finset 𝔸}
  {σs : St 𝔸 S X} {σ : Cfg 𝔸 S W Fml X}

/-- **The invariant of the RA pool, on runs**: `RInv` with the relation on runs (`Pool.RelRuns`)
for `Pool.RelRev`: no state that the pool with its parts reaches beside `g` has a fault, where `RInv`
has that each thread is safe with its part.  `RInv` gives it (`RInv.toRuns`), and the lemmas of the
runs of the RA pool are proved of it. -/
structure RInvRuns (R : Over M Mem) (sem : Fml → Set (Part 𝔸 W Fml)) (t₀ : 𝔸) (g : Part 𝔸 W Fml)
    (D : Finset 𝔸) (c : St 𝔸 S X × Views 𝔸) (m : Mem) (σ : Cfg 𝔸 S W Fml X) : Prop where
  /-- the erased configuration and the pool are related on runs -/
  rel : RelRuns M sem t₀ g D c.1 (R.erase m) σ
  /-- the views are current -/
  cur : CurAll R t₀ c.2 σ m

variable {R : Over M Mem}

/-- **(S) gives (R)**: the invariant gives the invariant on runs (`Pool.RelRev.toRuns`). -/
theorem RInv.toRuns {c : St 𝔸 S X × Views 𝔸} {m : Mem} (hI : RInv R sem t₀ g D c m σ) :
    RInvRuns R sem t₀ g D c m σ :=
  ⟨hI.rel.toRuns, hI.cur⟩

/-- The invariant on runs of a pool whose threads are safe is the invariant. -/
theorem RInvRuns.toInv {c : St 𝔸 S X × Views 𝔸} {m : Mem} (hI : RInvRuns R sem t₀ g D c m σ)
    (hG : GoodQRev M sem (mainPost t₀) D σ g) : RInv R sem t₀ g D c m σ :=
  ⟨hI.rel.toRel hG, hI.cur⟩

end RAV

end SSA
