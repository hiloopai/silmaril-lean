module

public import Silmaril.SSA.KrishnaswamiUnifCounting.Thread.PoolLazyBackStart.Thms

/-! Finite backward simulation for Neel Krishnaswami’s SC lazy observer.
An independent proof for finite paths with endpoint token agreement. See the `back_reach` proposal in *ssa-v2*,
`notes/concurrent/refinement.md` §4.15 at 710257e12e8dac0ef061768bb347ce4983dafd56.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/lazy-reach.md`. -/

@[expose] public section

universe u

namespace SSA.Pool.LazyReach

open Nom
open SSA.V710257e1.SC.Pool
open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

/-- State of a pool beside an observer. -/
abbrev State (S : ActSig.{u}) (E : SSA.Pool.Env 𝔸 W Fml Y) :=
  Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q

/-- One finite path with an empty source outbox throughout and safe actions before each transition. -/
def Path (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (L : SSA.Pool.Env 𝔸 W Fml Z)
    (u v : State S L) : Prop :=
  u.2.1.out = FMap.empty ∧ Relation.ReflTransGen
    (fun a b : State S L => (sys M sem L).tr a b ∧ SafeActs M a.2.1 ∧ b.2.1.out = FMap.empty) u v

/-- Krishnaswami’s `LzBackT` on system states. The displayed part may differ from
the stored part when the lazy observer is in the middle of a binding. -/
abbrev Related (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (fz : Z → Y) (bs : List (𝔸 × 𝔸)) (gh : BkGh 𝔸)
    (v : State S (Env.lazyOf M sem E G Rs F))
    (t : State S (SSA.SC.Pool.Env.liberal M sem E F)) : Prop :=
  LzBackT M sem E F fz bs gh v.1 v.2.1
    ((Env.lazyOf M sem E G Rs F).part v.2.2) (lzOf v.2.2) t.1 t.2.1 t.2.2

end SSA.Pool.LazyReach
