module

public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolLawGoals.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqPoolGoals.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolLawDetachFork.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolLawForkJoin.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolLawForkFork.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolLawGoals.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I}

theorem proof_poolLaw_acquireReleaseD16 (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) {Γ : Ctx S}
    {l : S.LTy} {L : LTyRD16 T.parts Γ l} {F : CAssnD16 T Γ} {m : WithTop ℕ} {O : Finset ℕ}
    (R : FmlInD16 T Γ) (v : Tm S .pure Γ (.base T.lck)) (r : CTmD16 T Γ l .reg)
    (hv : CValidRegD16 L (.acquire v (.release v r))
      (((obsAD16 T Γ m O).star (lockAD16 1 one_pos (le_refl 1) v R)).star F))
    (hv' : CValidRegD16 L r (((obsAD16 T Γ m O).star (lockAD16 1 one_pos (le_refl 1) v R)).star F)) :
    PoolEqAtD16 (.acquire v (.release v r)) r
      (((obsAD16 T Γ m O).star (lockAD16 1 one_pos (le_refl 1) v R)).star F) :=
  fun γ q hq D hD hqD => by
    have s1 : I.Mt.SafeDRev T.sem (fun _ => postDD16 L γ q.2) (fun _ => ∅) D
        ((CTmD16.acquire v (.release v r)).den γ) q.1 := hv γ q hq D hD hqD
    have s2 : I.Mt.SafeDRev T.sem (fun _ => postDD16 L γ q.2) (fun _ => ∅) D (r.den γ) q.1 :=
      hv' γ q hq D hD hqD
    rw [CTmD16.den_acquire, CTmD16.den_release] at s1 ⊢
    obtain ⟨x, f, ⟨o, lk, ho, hlk, hj₁⟩, -, hj⟩ := hq
    have hx : x.1 = cellAtD16 1 one_pos (le_refl 1) false v R γ := by
      have h := hj₁.1
      rw [ho.1] at h
      exact (join_func h (join_comm (join_emp lk.1))).trans hlk.1
    have hfull : Join f.1 (cell W (T.lckN.nm (I.val v γ)) (LCell.full false (R.at γ))) q.1 := by
      have h := join_comm hj.1
      rw [hx] at h
      exact h
    have e := Pool.EquivSRev.acquire_release hW1 (ModelD16.mt_equivariant hE) T.sem_smul hfull
      (safeD_univD16 s1) (safeD_univD16 s2)
    exact ⟨e.1.shows, e.2.shows⟩

theorem proof_poolLaw_forkJoin (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) {X Z : Type}
    [Nominal 𝔸 X] [Nominal 𝔸 Z] (P Q : T.Fml) (c : T.Tr Z) (r : T.Tr X) (hc : Tree.ChildStops c) :
    PoolEqTD16 T (forkTD16 T P Q c fun a => joinTD16 T a r) (Tree.bind c fun _ => r) :=
  fun D p _ hs hs' => by
    have key : forkTD16 T P Q c (fun a => joinTD16 T a r) =
        Tree.node (⟨.inr .fork, (P, Q)⟩ : (thrSigF 𝔸 T.Fml I.sig).Act)
          (Pool.fjK (fun e : PEmpty => e.elim) c r) :=
      congrArg (Tree.node _) (congrArg (Sum.elim _) (funext fun _ =>
        congrArg (Tree.bind c) (funext fun _ => Tree.thrOp_bind _ _ _)))
    have hs₁ : Pool.SafeRetRev I.Mt T.sem D (Tree.node (⟨.inr .fork, (P, Q)⟩ :
        (thrSigF 𝔸 T.Fml I.sig).Act) (Pool.fjK (fun e : PEmpty => e.elim) c r)) p := key ▸ hs
    have h := Pool.EquivSRev.fork_join hW1 (ModelD16.mt_equivariant hE) T.sem_smul hc hs₁ hs'
    exact (congrArg (fun x => Pool.EquivRev I.Mt T.sem D x (Tree.bind c fun _ => r) p) key).mpr h

end Ref

end SSA
