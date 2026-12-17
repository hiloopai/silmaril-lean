module

public import Silmaril.SSA.KrishnaswamiHereditaryEnd.Thread.PoolTotClDead.Thms
public import Silmaril.SSA.KrishnaswamiHereditaryEnd.Thread.PoolSoundAll.Thms
public import Silmaril.SSA.KrishnaswamiHereditaryEnd.Thread.PoolTripleRuns.Thms
public import Silmaril.SSA.KrishnaswamiRunSafety.Thread.PoolLeRSeq.Thms
public import Silmaril.SSA.KrishnaswamiClosedRuns.Thread.PoolClosedStuckRuns.Thms
import Silmaril.Proofs.SSA.KrishnaswamiHereditaryEnd.Thread.PoolTotClEnd

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolTotClEnd.lean
   Revision 2cf150eaba886f3be0bd3ebb420418dd3dac3aef. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA

open _root_.SSA.Pool
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace SC.Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {lvl : Fml → ℕ}
  {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {Rk : 𝔸 → Ordinal.{u}}

/-- **A pool with the invariant comes to no fault**, beside an environment with names that it
fits, from a state whose names are known. -/
theorem GoodCl.sound (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {E : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {q : E.Q}
    (hG : GoodCl M sem lvl D σ Rk) (hK : Known E D σ q) (hfit : Fits sem σ (E.part q)) :
    Sound M sem E (D, σ, q) :=
  GoodCl.proof_sound hW hM hE hI hsem hG hK hfit

/-- **A pool with the invariant shows no divergence and is not stuck**, beside the environment
that does not move, whose part has no held cell: no run of the pool comes to a state from which
the threads step for ever or one is at `⊥`, and none comes to a dead state with a thread. -/
theorem GoodCl.quiet (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {g : Part 𝔸 W Fml} (hg : NoHeld g) (hG : GoodCl M sem lvl D σ Rk)
    (hK : Known (SSA.Pool.Env.still X g) D σ PUnit.unit) (hfit : Fits sem σ g) :
    ¬ DivAt M sem (SSA.Pool.Env.still X g) D σ PUnit.unit PUnit.unit ∧
      ¬ StuckAt M sem (SSA.Pool.Env.still X g) D σ PUnit.unit PUnit.unit :=
  GoodCl.proof_quiet hW hM hE hI hsem hg hG hK hfit

omit [NomSepAlg 𝔸 W] in
/-- A part with no token has no held cell. -/
theorem noHeld_world (w : W) : NoHeld ((w, emp) : Part 𝔸 W Fml) :=
  proof_noHeld_world w

/-- **The end theorem for (T⇓).**  A closed tree that is in (T⇓) at each state of the
precondition, at the top level with no lock, for a thread that does not stop, has the total
triple at the scheduler: no run faults, a result is in `𝒬` with the frame kept, and no run
diverges or is blocked. -/
theorem TotCl.run_tripleTotal (hW1 : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hnb : ∀ a w, M.step a w ≠ some ∅)
    {𝒬 : Set (X × Part 𝔸 W Fml)} {s𝒬 : Finset 𝔸} (h𝒬 : Supports (↑s𝒬 : Set 𝔸) 𝒬)
    {Pre : Set W} {c : Tree (thrSigF 𝔸 Fml S).R X}
    (H : ∀ h ∈ Pre, ∃ D, supp h ⊆ D ∧
      TotCl M sem lvl (retPost True 𝒬) (fun _ _ => ∅) D c ((h, emp) : Part 𝔸 W Fml) ⊤ ∅) :
    M.withSched.TripleTotal (run (St.init (Tree.forget c))) Pre (Machine.plus 𝒬) :=
  TotCl.proof_run_tripleTotal hW1 hM hE hI hsem hnb h𝒬 H

end SC.Pool

end SSA
