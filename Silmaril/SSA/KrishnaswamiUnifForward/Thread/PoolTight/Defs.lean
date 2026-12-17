module

public import Silmaril.SSA.Krishnaswami.Thread.PoolForget.Thms
public import Silmaril.SSA.KrishnaswamiLiberalJoin.Run.SysLive.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolTight.lean
   Revision c314fd3e43d75001809225c02af0b151f555c373. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA.Vc314fd3e.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

/-- **`E` with tight moves**: a move of `E` says that only the names that it makes are known after
it. -/
def Env.tight (E : SSA.Pool.Env 𝔸 W Fml X) : SSA.Pool.Env 𝔸 W Fml X where
  Q := E.Q
  part := E.part
  move q B N l acc q' := N = B ∧ ∃ N₀, E.move q B N₀ l acc q'

instance Env.tightMulAction (E : SSA.Pool.Env 𝔸 W Fml X) [MulAction (FinPerm 𝔸) E.Q] :
    MulAction (FinPerm 𝔸) (Env.tight E).Q :=
  inferInstanceAs (MulAction (FinPerm 𝔸) E.Q)

/-- A state of a run beside `E.tight` (whose names are known), and a state beside `E` with the
pool and the state of the environment renamed by a permutation that fixes `D₀`. -/
def TightRel (E : SSA.Pool.Env 𝔸 W Fml X) [MulAction (FinPerm 𝔸) E.Q] (D₀ : Finset 𝔸)
    (v : Finset 𝔸 × Cfg 𝔸 S W Fml X × (Env.tight E).Q) (u : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q) :
    Prop :=
  D₀ ⊆ v.1 ∧ Known (Env.tight E) v.1 v.2.1 v.2.2 ∧
    ∃ π : FinPerm 𝔸, (∀ a ∈ D₀, π a = a) ∧ u.2 = (π • v.2.1, π • v.2.2)

end

end SSA.Vc314fd3e.SC.Pool
