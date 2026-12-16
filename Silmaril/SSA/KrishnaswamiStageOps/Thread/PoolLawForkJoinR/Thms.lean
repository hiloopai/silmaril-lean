module

public import Silmaril.SSA.KrishnaswamiStageOps.Thread.PoolLawForkJoin.Thms
public import Silmaril.SSA.KrishnaswamiStageOps.Thread.PoolLawR.Thms
import Silmaril.Proofs.SSA.KrishnaswamiStageOps.Thread.PoolLawForkJoinR

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLawForkJoinR.lean
   Revision e12336bd2bf1086fc0c25a4b0fdf748215ba19a5. See docs/ssa/ssa-v2/krishnaswami-stage-ops.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {E : Env 𝔸 W Fml X}

section Tbl

variable {a t : 𝔸} {Q : Fml} {σ τ : Cfg 𝔸 S W Fml X}

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [(k : S.Kind) → Nominal 𝔸 (S.Arg k)]
  [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- The entries of the threads other than the child are the same. -/
theorem FJ.th_of_ne (h : FJ a t Q σ τ) {b : 𝔸} (hb : b ≠ a) : τ.th.val b = σ.th.val b :=
  FJ.proof_th_of_ne h hb

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [(k : S.Kind) → Nominal 𝔸 (S.Arg k)]
  [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- The locks are the same. -/
theorem FJ.lk_eq (h : FJ a t Q σ τ) : τ.lk = σ.lk :=
  FJ.proof_lk_eq h

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [(k : S.Kind) → Nominal 𝔸 (S.Arg k)]
  [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- A thread that has stopped in the pool that has not forked is not running in the other. -/
theorem FJ.th_down (h : FJ a t Q σ τ) (b : 𝔸) (Q₁ : Fml) (pq : Part 𝔸 W Fml)
    (e : σ.th.val b = some (Q₁, .stopped pq)) (Q' : Fml) :
    τ.th.val b ≠ some (Q', .running) :=
  FJ.proof_th_down h b Q₁ pq e Q'

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [(k : S.Kind) → Nominal 𝔸 (S.Arg k)]
  [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- A thread that has stopped in the pool that has forked is not running in the other. -/
theorem FJ.th_up (h : FJ a t Q σ τ) (b : 𝔸) (Q₁ : Fml) (pq : Part 𝔸 W Fml)
    (e : τ.th.val b = some (Q₁, .stopped pq)) (Q' : Fml) :
    σ.th.val b ≠ some (Q', .running) :=
  FJ.proof_th_up h b Q₁ pq e Q'

end Tbl

variable [MulAction (FinPerm 𝔸) E.Q] {t : 𝔸} {P Q : Fml}
  {κs : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X}
  {Z : Type u} {c : Tree (thrSigF 𝔸 Fml S).R Z} {r : Tree (thrSigF 𝔸 Fml S).R X}
  {p : Part 𝔸 W Fml}

/-- **From left to right: where the pool of `fork c (a. join a; r)` is dead, the pool of `c ; r` is.** -/
theorem FJStoppedRel.dead (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {n : ℕ} {u w : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : FJStoppedRel M sem E t P Q κs c r p n u w) (hG : Sound M sem E u)
    (hK' : Known E w.1 w.2.1 w.2.2) (hne : u.2.1.pool.dom ≠ ∅) (hd : (sys M sem E).Dead u) :
    ∃ w', (sys M sem E).SReach w w' ∧ w'.2.1.pool.dom ≠ ∅ ∧ (sys M sem E).Dead w' :=
  FJStoppedRel.proof_dead hW hE hsem h hG hK' hne hd

/-- **From right to left: where the pool of `c ; r` is dead, the pool of `fork c (a. join a; r)` after its
`fork` is, or it comes to the same pool by the `stop` of the child and the `join`.** -/
theorem JFRel.dead (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {n : ℕ} {u w : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : JFRel M sem E t Q κs Z r n u w) (hG : Sound M sem E u)
    (hK' : Known E w.1 w.2.1 w.2.2) (hne : u.2.1.pool.dom ≠ ∅) (hd : (sys M sem E).Dead u) :
    ∃ w', (sys M sem E).SReach w w' ∧ w'.2.1.pool.dom ≠ ∅ ∧ (sys M sem E).Dead w' :=
  JFRel.proof_dead hW hE hsem h hG hK' hne hd

omit [MulAction (FinPerm 𝔸) E.Q] in
/-- **What `fork c (a. join a; r)` shows on runs, `c ; r` shows**, at each part with which both are safe, for
a body in which no child of a `fork` returns. -/
theorem LeR.fork_join (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸} (hc : Tree.ChildStops c)
    (hs : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.node ⟨.inr .fork, (P, Q)⟩ (fjK κs c r)) p)
    (hs' : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.bind c fun _ => r) p) :
    LeR M sem (fun _ => ∅) D (Tree.node ⟨.inr .fork, (P, Q)⟩ (fjK κs c r))
      (Tree.bind c fun _ => r) p :=
  LeR.proof_fork_join hW hE hsem hc hs hs'

omit [MulAction (FinPerm 𝔸) E.Q] in
/-- **What `c ; r` shows on runs, `fork c (a. join a; r)` shows**, at each part with which both are safe, for
a body in which no child of a `fork` returns. -/
theorem LeR.join_fork (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸} (hc : Tree.ChildStops c)
    (hs : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.node ⟨.inr .fork, (P, Q)⟩ (fjK κs c r)) p)
    (hs' : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.bind c fun _ => r) p) :
    LeR M sem (fun _ => ∅) D (Tree.bind c fun _ => r)
      (Tree.node ⟨.inr .fork, (P, Q)⟩ (fjK κs c r)) p :=
  LeR.proof_join_fork hW hE hsem hc hs hs'

omit [MulAction (FinPerm 𝔸) E.Q] in
/-- **`fork-join`, on runs**: `fork[P, Q] c (a. join a; r) ≃ c ; r`, at each part with which both are safe, for a
body in which no child of a `fork` returns. -/
theorem EquivR.fork_join (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸} (hc : Tree.ChildStops c)
    (hs : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.node ⟨.inr .fork, (P, Q)⟩ (fjK κs c r)) p)
    (hs' : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.bind c fun _ => r) p) :
    EquivR M sem (fun _ => ∅) D (Tree.node ⟨.inr .fork, (P, Q)⟩ (fjK κs c r))
      (Tree.bind c fun _ => r) p :=
  ⟨LeR.fork_join hW hE hsem hc hs hs', LeR.join_fork hW hE hsem hc hs hs'⟩

end Pool

end SSA
