module

public import Silmaril.SSA.KrishnaswamiPoolLazySeen.Thread.PoolLazy.Thms

/- Independent Silmaril comparison of Neel Krishnaswami's lazy observer
   at dc3d3179 and 93091d3d. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA.V93091d3d.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml Y Z Q : Type u} [Nominal 𝔸 Fml]
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [MulAction (FinPerm 𝔸) Q] {M : Machine 𝔸 S W}

/-- Erase the history field added to the rest state at 93091d3d. -/
def LzSt.forget (x : LzSt 𝔸 S W Fml Y Q) : SSA.SC.Pool.LzSt 𝔸 S W Fml Y Q :=
  ⟨x.pool, x.prod, x.env, x.wait, x.priv, x.bound⟩

/-- Extend a dc3d3179 state with a specified history. -/
def LzSt.record (x : SSA.SC.Pool.LzSt 𝔸 S W Fml Y Q) (sn : Finset 𝔸) : LzSt 𝔸 S W Fml Y Q :=
  ⟨x.pool, x.prod, x.env, x.wait, x.priv, x.bound, sn⟩

/-- The literal names remembered even after swaps. Each swap records both endpoints. -/
def LzSt.history (x : LzSt 𝔸 S W Fml Y Q) : Set 𝔸 :=
  {a | a ∈ x.seen ∨ ∃ b ∈ x.bound, a = b.1 ∨ a = b.2}

/-- A middle state already stores the updated history in its saved successor. -/
def lazyHistory : LzSt 𝔸 S W Fml Y Q ⊕ (LzSt 𝔸 S W Fml Y Q × Part 𝔸 W Fml) → Set 𝔸 :=
  Sum.elim LzSt.history fun x => x.1.history

end SSA.V93091d3d.SC.Pool
