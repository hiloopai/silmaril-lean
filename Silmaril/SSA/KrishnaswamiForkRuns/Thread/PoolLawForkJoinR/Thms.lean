module

public import Silmaril.SSA.KrishnaswamiStageOps.Thread.PoolLawForkJoinR.Thms
public import Silmaril.SSA.KrishnaswamiForkRuns.Thread.PoolLawForkJoin.Thms
public import Silmaril.SSA.KrishnaswamiForkRuns.Thread.PoolLawRuns.Thms
import Silmaril.Proofs.SSA.KrishnaswamiForkRuns.Thread.PoolLawForkJoinR

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLawForkJoinR.lean
   Revision e04d168ec2635047a28e811ac3a9ae083c458cab.
   See docs/ssa/ssa-v2/comparisons/krishnaswami-fork-scheduling.md. -/

public section

universe u

namespace SSA

open Nom SepAlg Pool
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {E : SSA.Pool.Env 𝔸 W Fml X}

variable [MulAction (FinPerm 𝔸) E.Q] {t : 𝔸} {P Q : Fml}
  {κs : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X}
  {Z : Type u} {c : Tree (thrSigF 𝔸 Fml S).R Z} {r : Tree (thrSigF 𝔸 Fml S).R X}
  {p : Part 𝔸 W Fml}

namespace Ve04d168e.SC.Pool

/-- Match a deadlock with a nonempty pool after finitely many autonomous target steps. -/
theorem FJRel.dead (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {n : ℕ} {u w : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : FJRel M sem E t P Q κs c r p n u w) (hG : Sound M sem E u)
    (hK' : Known E w.1 w.2.1 w.2.2) (hne : u.2.1.pool.dom ≠ ∅) (hd : (sys M sem E).Dead u) :
    ∃ w', (sys M sem E).SReach w w' ∧ w'.2.1.pool.dom ≠ ∅ ∧ (sys M sem E).Dead w' :=
  Proofs.FJRel.dead hW hE hsem h hG hK' hne hd

/-- Match a deadlock with a nonempty pool after finitely many autonomous target steps. -/
theorem JFRel.dead (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {n : ℕ} {u w : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : JFRel M sem E t Q κs Z r n u w) (hG : Sound M sem E u)
    (hK' : Known E w.1 w.2.1 w.2.2) (hne : u.2.1.pool.dom ≠ ∅) (hd : (sys M sem E).Dead u) :
    ∃ w', (sys M sem E).SReach w w' ∧ w'.2.1.pool.dom ≠ ∅ ∧ (sys M sem E).Dead w' :=
  Proofs.JFRel.dead hW hE hsem h hG hK' hne hd

end Ve04d168e.SC.Pool

namespace V4b3f8f5b.SC.Pool

omit [MulAction (FinPerm 𝔸) E.Q] in
/-- Compare the immediate join with the inline body on valid runs, including possible deadlock. -/
theorem LeR.fork_join_runs (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸} (hc : Tree.ChildStops c)
    (hv : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.node ⟨.inr .fork, (P, Q)⟩ (fjK κs c r)) p)
    (hv' : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.bind c fun _ => r) p) :
    LeR M sem (fun _ => ∅) D (Tree.node ⟨.inr .fork, (P, Q)⟩ (fjK κs c r))
      (Tree.bind c fun _ => r) p :=
  Ve04d168e.SC.Pool.Proofs.LeR.fork_join_runs hW hE hsem hc hv hv'

omit [MulAction (FinPerm 𝔸) E.Q] in
/-- Compare the inline body with the immediate join on valid runs, including possible deadlock. -/
theorem LeR.join_fork_runs (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸} (hc : Tree.ChildStops c)
    (hv : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.node ⟨.inr .fork, (P, Q)⟩ (fjK κs c r)) p)
    (hv' : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.bind c fun _ => r) p) :
    LeR M sem (fun _ => ∅) D (Tree.bind c fun _ => r)
      (Tree.node ⟨.inr .fork, (P, Q)⟩ (fjK κs c r)) p :=
  Ve04d168e.SC.Pool.Proofs.LeR.join_fork_runs hW hE hsem hc hv hv'

omit [MulAction (FinPerm 𝔸) E.Q] in
/-- Eliminate a fork followed by an immediate join. The body satisfies `ChildStops` and both trees
are valid with an empty parent stop post. -/
theorem EquivR.fork_join_runs (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸} (hc : Tree.ChildStops c)
    (hv : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.node ⟨.inr .fork, (P, Q)⟩ (fjK κs c r)) p)
    (hv' : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.bind c fun _ => r) p) :
    EquivR M sem (fun _ => ∅) D (Tree.node ⟨.inr .fork, (P, Q)⟩ (fjK κs c r))
      (Tree.bind c fun _ => r) p :=
  ⟨LeR.fork_join_runs hW hE hsem hc hv hv',
    LeR.join_fork_runs hW hE hsem hc hv hv'⟩

end V4b3f8f5b.SC.Pool

namespace Ve04d168e.SC.Pool

omit [MulAction (FinPerm 𝔸) E.Q] in
/-- Apply the run order to the immediate join given threadwise safety of both trees. -/
theorem LeR.fork_join (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸} (hc : Tree.ChildStops c)
    (hs : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.node ⟨.inr .fork, (P, Q)⟩ (fjK κs c r)) p)
    (hs' : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.bind c fun _ => r) p) :
    LeR M sem (fun _ => ∅) D (Tree.node ⟨.inr .fork, (P, Q)⟩ (fjK κs c r))
      (Tree.bind c fun _ => r) p :=
  V4b3f8f5b.SC.Pool.LeR.fork_join_runs hW hE hsem hc
    (hs.validRuns (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl))
    (hs'.validRuns (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl))

omit [MulAction (FinPerm 𝔸) E.Q] in
/-- Apply the run order to the inline body given threadwise safety of both trees. -/
theorem LeR.join_fork (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸} (hc : Tree.ChildStops c)
    (hs : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.node ⟨.inr .fork, (P, Q)⟩ (fjK κs c r)) p)
    (hs' : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.bind c fun _ => r) p) :
    LeR M sem (fun _ => ∅) D (Tree.bind c fun _ => r)
      (Tree.node ⟨.inr .fork, (P, Q)⟩ (fjK κs c r)) p :=
  V4b3f8f5b.SC.Pool.LeR.join_fork_runs hW hE hsem hc
    (hs.validRuns (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl))
    (hs'.validRuns (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl))

end Ve04d168e.SC.Pool

end SSA

namespace SSA.SC.Pool.LeR
export _root_.SSA.V4b3f8f5b.SC.Pool.LeR (fork_join_runs join_fork_runs)
end SSA.SC.Pool.LeR

namespace SSA.SC.Pool.EquivR
export _root_.SSA.V4b3f8f5b.SC.Pool.EquivR (fork_join_runs)
end SSA.SC.Pool.EquivR
