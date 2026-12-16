module

public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolShows.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolShows.lean
   Revision b38772309c535fd1b8fd0c80639f50b3617641aa. See docs/ssa/guides/ssa-krishnaswami-b387.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
  {E : Env 𝔸 W Fml X}

variable [MulAction (FinPerm 𝔸) E.Q]

/-- **What the state `u` shows, the state `v` shows**, up to a renaming that fixes the names `G`: that a
finite run comes to a state in `Φ`, and diverges there if `d`; and that a run is infinite. -/
structure ShLeB387 (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : Env 𝔸 W Fml X)
    [MulAction (FinPerm 𝔸) E.Q] (G : Finset 𝔸)
    (u v : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q) : Prop where
  /-- a finite run -/
  fin : ∀ (Φ : Cfg 𝔸 S W Fml X × E.Q → Prop) (d : Bool), Shown Φ d →
    (sys M sem E).Fin (fun w => Φ w.2) d u → (sys M sem E).Fin (fun w => UpTo G Φ w.2) d v
  /-- an infinite run -/
  inf : (sys M sem E).Inf u → (sys M sem E).Inf v

end Pool

end SSA
