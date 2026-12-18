module

public import Silmaril.SSA.StagePrefix.Runs.Thms
public import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazyPreKeep.Thms
import Silmaril.Proofs.SSA.StagePrefix.Keep

/-! Independent proofs for the loop stage proposed by Neel Krishnaswami
in *ssa-v2*, §4.15. See `docs/ssa/ssa-v2/comparisons/stage-prefix.md`. -/

public section

universe u

namespace SSA.Pool.StagePrefix

open Nom SepAlg SSA.Ve2a996fe.SC.Pool
open StageLink (Apart)
open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W Fml Y A : Type u}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}
  {R : Y ⊕ A → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}

variable {ok : (Env.lazyOf M sem E G R F).Q → Prop} {u v : Point S E A}

/-- Preserve Krishnaswami's pre-collection invariant and either strength of
ID separation. The heap guard follows from `PreStart.free_of_part` at a
liberal entry. It is kept verbatim on a step and recovered on a move. -/
theorem keep (w1 : NomSepAlg.W1 𝔸 W) (ni : M.NoInvent) (pers : ∀ a, M.PersAct a)
    (named : E.Named G) (start : AtStart u) (h : (before M sem ((Env.lazyOf M sem E G R F).gate ok)).Reach u v) :
    let x := lzOf u.2.2.1
    let y := lzOf v.2.2.1
    PreStart M sem E G R F u.1 u.2.1 x.prod x.env x.seen →
    Disjoint (supp (𝔸 := 𝔸) x.prod.1) x.env.free →
    PreStart M sem E G R F v.1 v.2.1 y.prod y.env y.seen ∧
    Disjoint (supp (𝔸 := 𝔸) y.prod.1) y.env.free ∧
    (PreOut u.2.1 x.env → PreOut v.2.1 y.env) ∧ (Apart u.2.1 x.env → Apart v.2.1 y.env) :=
  Proofs.keep w1 ni pers named start h

end SSA.Pool.StagePrefix
