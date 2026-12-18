module

public import Silmaril.SSA.KrishnaswamiForwardHeap.Product.PoolLazyFwdThr.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdThrBaseA.lean
   Revision f0941925ff744392f35ff862be1fee22e9cd6ad8. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA.Vf0941925.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt stripTok markHeld stripTok_empty markHeld_empty)
open _root_.SSA.Ve2a996fe.SC.Pool
open _root_.SSA.V15c66f83.SC.Pool
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

/-- **The state of the rest layer after a step of a thread of the rest by `LzThr.out`**: the pool of
the rest `σ₂'`, the product `g₁'`, and the names seen with the names made `B` and those of the label
`l`. -/
noncomputable abbrev LzSt.ftbOut {Q : Type u} (x : LzSt 𝔸 S W Fml Y Q) (σ₂' : Cfg 𝔸 S W Fml Y)
    (g₁' : Part 𝔸 W Fml) (B : Finset 𝔸) (l : MvLbl 𝔸 W Fml Z) : LzSt 𝔸 S W Fml Y Q :=
  ⟨σ₂', g₁', x.env, x.wait, x.priv, x.bound, x.seen ∪ B ∪ l.names, x.park⟩

end SSA.Vf0941925.SC.Pool
