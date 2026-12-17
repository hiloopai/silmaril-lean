module

public import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazyFwd.Thms
public import Silmaril.SSA.KrishnaswamiForwardGuard.Continuation.PoolLazyFwdContLem.Thms
import Silmaril.Proofs.SSA.KrishnaswamiFreeShown.Thread.PoolLazyFwdContLem

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdContLem.lean
   Revision e2a996fe3f3f08d3454da360d261b7ca5561746a. See NOTICES/KrishnaswamiSSA. -/

public section

universe u
namespace SSA.Ve2a996fe.SC.Pool
open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (markHeld markHeld_empty markHeld_smul stripTok stripTok_empty stripTok_smul LibSt LbThr)
open scoped Pointwise ProdAlg
open _root_.SSA.V4e6bef02.SC.Pool (resume_start_prod exists_fresh_pairs part_setThr_putTok slots_setThr_putTok supports_of_join supports_opt_of_val)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

/-- **A lazy `cont` from a state with no thread of the rest forces the part shown to be the part of
the environment under the rest layer.**  The move of the rest layer (`LzThr`) builds the product of the
new pool of the rest over `E.part q`; the move of the pool joins the part of the result to the part
`g` shown before; by cancellation `g = E.part q`.  So at a state of `FwdAt` at the first disjunct of
`phase` whose part shown is not the part of the liberal environment, the real `cont` has no lazy
counterpart. -/
theorem cont_start_part {E₁ : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E₁.Q] {G : Finset 𝔸}
    {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {g : Part 𝔸 W Fml} {q : E₁.Q} {sn B N : Finset 𝔸} {s : 𝔸} {z : Z} {r : Part 𝔸 W Fml}
    {tk : Option Fml} {x₁ : LzSt 𝔸 S W Fml Y E₁.Q} {σ σ' : Cfg 𝔸 S W Fml Z}
    (hm : LzThr M sem E₁ G Rs (LzSt.start S Y g q sn) B N (.cont s z r tk) x₁)
    (hmv : Move sem σ g (.cont s z r tk) σ' (LzSt.shown x₁)) : g = E₁.part q :=
  proof_cont_start_part hm hmv

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

variable {Zr : Type u} [Nominal 𝔸 Zr]

/-- The part shown with no entry of the own table and no entry made is the product. -/
theorem LzSt.shown_of_empty {Q : Type u} {x : LzSt 𝔸 S W Fml Y Q} (hl : x.pool.lk = FMap.empty)
    (hp : x.priv = ∅) : (LzSt.shown x) = x.prod :=
  LzSt.proof_shown_of_empty hl hp

end

end SSA.Ve2a996fe.SC.Pool
