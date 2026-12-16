module

public import Silmaril.SSA.Krishnaswami.Thread.Total.Thms
public import Silmaril.SSA.ParallelAudit.Associate.Thms
public import Silmaril.SSA.ParallelAudit.Choice.Thms
public import Silmaril.SSA.ParallelAudit.Divergence.Thms
public import Silmaril.SSA.ParallelAudit.Extend.Thms
public import Silmaril.SSA.ParallelAudit.Observe.Thms
public import Silmaril.SSA.ParallelAudit.Release.Thms
public import Silmaril.SSA.ParallelAudit.Shares.Thms
public import Silmaril.SSA.ParallelAudit.Select.Thms
public import Silmaril.SSA.ParallelAudit.Transfer.Thms
public import Silmaril.SSA.ParallelAudit.Untracked.Thms
public import Silmaril.SSA.ParallelAudit.Witness.Thms
import Silmaril.Proofs.SSA.ParallelAudit.Progress

/-! **Neel Krishnaswami**, *ssa-v2*, `notes/lab-assertions-threads.md` §§9.1–9.4.
New Silmaril proofs answer the question about the greatest safety
relation with the total clauses. See NOTICES/KrishnaswamiSSA for provenance.
-/

public section

universe u

namespace SSA.Machine

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] {M : Machine 𝔸 S W}

/-- A finite blocking path must block in some round. The loop needs
neither a variant nor a supported invariant. Diverging paths are allowed. -/
theorem Safe.dagger_not_blocked (hE : M.Equivariant) {c : X → Tree S.R (Y ⊕ X)}
    {sc : Finset 𝔸} (hcs : FunSupports (↑sc : Set 𝔸) c) {Q : Set (Y × W)} {J : Set (X × W)}
    (hc : ∀ x h, (x, h) ∈ J → ∃ D, M.Safe {emp} D (c x) h (fun _ => sumPost Q J))
    (hn : ∀ x h, (x, h) ∈ J → ∀ g w, Join h g w → ¬ M.Blocked (c x) w)
    {x : X} {h g w : W} (hx : (x, h) ∈ J) (hj : Join h g w) :
    ¬ M.Blocked (Tree.dagger c x) w :=
  ParallelProofs.dagger_not_blocked hE hcs hc hn hx hj

variable {Fml : Type u} [Nominal 𝔸 Fml]
  {tot : Prop} {sem : Fml → Set (Part 𝔸 W Fml)} {lvl : Fml → ℕ}
  {ρ : Type*} {Sf : ρ → SafeRel 𝔸 S W Fml X} {lt : ρ → ρ → Prop}
  {𝒬 : Set (X × Part 𝔸 W Fml)} {μ : Multiset ρ} {D : Finset 𝔸}
  {σ : St 𝔸 S X} {k g w : W}

/-- Progress for an arbitrary staged world with the total clauses,
even if the relation on stages is not well founded. -/
theorem GoodPool.run_not_blocked (hSt : M.Stages tot sem lvl Sf lt) (htot : tot)
    (hE : M.Equivariant) (hW : NomSepAlg.W1 𝔸 W)
    (hG : GoodPool tot sem lvl Sf 𝒬 μ D σ k) (hj : Join k g w) :
    ¬ M.withSched.Blocked (run σ) w :=
  ParallelProofs.run_not_blocked hSt htot hE hW hG hj

/-- The greatest relation with the wait and progress checks switched
on excludes deadlock and empty action outcomes in every frame. -/
theorem SafeT.run_not_blocked [Nonempty Fml] (hE : M.Equivariant) (hW : NomSepAlg.W1 𝔸 W)
    {c : Tree (thrSig 𝔸 S).R X}
    (hs : M.SafeT True sem lvl (retPost True 𝒬) (fun _ _ => ∅) D c
      ((k, emp) : Part 𝔸 W Fml) ⊤ ∅) (hk : supp k ⊆ D) (hj : Join k g w) :
    ¬ M.withSched.Blocked (run (St.init c)) w := by
  obtain ⟨_, hG⟩ := goodPool_init stages_safeT (r₀ := PUnit.unit) hs hk
  exact hG.run_not_blocked stages_safeT trivial hE hW hj

end SSA.Machine
