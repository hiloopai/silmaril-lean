module

public import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazyBack.Defs
public import Silmaril.SSA.KrishnaswamiUnifForward.Thread.PoolLazyFwd.Shared.Defs
public import Silmaril.SSA.KrishnaswamiUnifRuns.Thread.PoolUnifRuns.Defs

/-! Validity at the entry to a stage of Neel Krishnaswami's SC loop argument,
`notes/concurrent/refinement.md` §4.15, ssa-v2 at
`b8884ccbb1015da71537e83bd9d5c1c0ff11c642`. Independent extension.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/comparisons/stage-valid.md`. -/

@[expose] public section

universe u

namespace SSA.Pool.StageValid

open Nom SepAlg SSA.Ve2a996fe.SC.Pool
open SSA.SC.Pool (LibSt)
open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
  {W Fml A A' Y : Type u} [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 A] [Nominal 𝔸 A'] [Nominal 𝔸 Y]

/-- State validity for the two readings of the original round, the public
round and the original loop, all with the *actual* liberal state. -/
structure Entries (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (E : Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (G : Finset 𝔸)
    (R : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)) (J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml))
    (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) (c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A'))
    (τ : A → A') (D : Finset 𝔸) (T : Tbl 𝔸 W Fml) (t : 𝔸) (a : A)
    (p : Part 𝔸 W Fml) (tk : Option Fml) (o : LibSt 𝔸 S W Fml Y E.Q) (sn : Finset 𝔸) : Prop where
  /-- The real round runs beside the observer that resumes from an original result. -/
  real :
    let g := (SSA.SC.Pool.Env.liberal M sem E F).part o
    Valid M sem (SSA.Vc314fd3e.SC.Pool.Env.goOn M sem E F (Tree.go c))
      (fun K => sumPost Set.univ (J K)) (fun _ => ∅) t
      (D, Cfg.one T t (c a) p tk, ((LzSt.start S Y g o sn).pool, g, o))
  /-- Mapping an original result gives the public postcondition. -/
  mapped :
    let g := (SSA.SC.Pool.Env.liberal M sem E F).part o
    Valid M sem (Env.lazyOf M sem E G R F) (fun K => sumPost Set.univ (J' K)) (fun _ => ∅) t
      (D, Cfg.one T t (Tree.bind (c a) (Tree.rmap τ)) p tk, .inl (LzSt.start S Y g o sn))
  /-- The public body has its own validity proof at the same observer. -/
  publicRound :
    let g := (SSA.SC.Pool.Env.liberal M sem E F).part o
    Valid M sem (Env.lazyOf M sem E G R F) (fun K => sumPost Set.univ (J' K)) (fun _ => ∅) t
      (D, Cfg.one T t (c' (τ a)) p tk, .inl (LzSt.start S Y g o sn))
  /-- The loop beside the liberal observer supplies `Sound` for splitting a run. -/
  loop :
    Valid M sem (SSA.SC.Pool.Env.liberal M sem E F) (fun _ => Set.univ) (fun _ => ∅) t
      (D, Cfg.one T t (Tree.dagger c a) p tk, o)

end SSA.Pool.StageValid
