module

public import Silmaril.SSA.KrishnaswamiDec16.RA.Forward.Thms
public import Silmaril.SSA.KrishnaswamiDec16.RA.SchedNom.Thms
public import Silmaril.SSA.KrishnaswamiDec16.RA.Out.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolAdequacy.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Closed.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped ProdAlg

namespace RAV

open Pool Machine

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{0}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {Mem : Type} [NomSepAlg 𝔸 Mem]
  {W : Type} [NomSepAlg 𝔸 W] {M : Machine 𝔸 S W} {Fml : Type} [Nominal 𝔸 Fml] {X : Type}
  [Nominal 𝔸 X] {R : Over M Mem} {sem : Fml → Set (Part 𝔸 W Fml)} {t₀ : 𝔸} {g : Part 𝔸 W Fml}
  {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X}

theorem RInv.proof_not_faultsIn :
    ∀ (n : ℕ) (D : Finset 𝔸) (c : St 𝔸 S X × Views 𝔸) (m : Mem) (σ : Cfg 𝔸 S W Fml X),
      RInv R sem t₀ g D c m σ → ¬ M.PoolFaults c.1 (R.erase m) → ¬ RPoolFaultsIn R.MR n c m
  | 0, _, _, _, _, hI, hsc => hI.not_fault fun hf => hsc ⟨_, _, .refl _ _, hf⟩
  | n + 1, D, c, m, _, hI, hsc => fun h => by
    obtain ⟨B, c', m', hs, hd, hn⟩ := h.avoid R.equivariant D
    obtain ⟨D', σ', hI'⟩ := hI.forward hs hd
    refine RInv.proof_not_faultsIn n D' c' m' σ' hI' (fun hf => hsc ?_) hn
    obtain ⟨σ₁, w₁, hr, hf₁⟩ := hf
    exact ⟨σ₁, w₁, .step (hs.erase R) hr, hf₁⟩

theorem RInv.proof_not_faults {c : St 𝔸 S X × Views 𝔸} {m : Mem} (hI : RInv R sem t₀ g D c m σ)
    (hsc : ¬ M.PoolFaults c.1 (R.erase m)) : ¬ RPoolFaults R.MR c m := fun h => by
  obtain ⟨n, hn⟩ := h.faultsIn
  exact RInv.proof_not_faultsIn n D c m σ hI hsc hn

variable [Nonempty Fml] {c : Tree (thrSigF 𝔸 Fml S).R X} {h : W} {m : Mem} {V : RA.View 𝔸}

theorem proof_safeRet_not_rfaults (hs : SafeRetRev M sem D c ((h, emp) : Part 𝔸 W Fml))
    (hh : supp h ⊆ D) (hcur : R.CurAt V h m) :
    ¬ RPoolFaults R.MR (St.init (Tree.forget c), Views.init V) m := by
  obtain ⟨t₀⟩ : Nonempty 𝔸 := inferInstance
  obtain ⟨p, ⟨q, hq⟩, rfl, -⟩ := id hcur
  have hj : Join (R.erase p) (R.erase q) (R.erase m) := join_comm (R.erase_join hq)
  have hsc : ¬ M.PoolFaults (St.init (Tree.forget c)) (R.erase m) := fun hf =>
    safeD_not_faultsRev R.sc_equivariant R.sc_w1 hs hh hj ((faults_run_iff R.sc_equivariant).2 hf)
  have hs' : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) (insert t₀ D) c
      ((R.erase p, emp) : Part 𝔸 W Fml) :=
    SafeDRev.weaken hs (Finset.subset_insert _ _) (fun _ _ _ => subset_rfl)
      (fun _ _ _ => subset_rfl)
  have hF : FitsAt sem (Cfg.closed t₀ c ((R.erase p, emp) : Part 𝔸 W Fml) : Cfg 𝔸 S W Fml X)
      ((R.erase q, emp) : Part 𝔸 W Fml) (R.erase m, (emp : Tok 𝔸 Fml)) :=
    fitsAt_closed ⟨hj, join_emp emp⟩
  exact (RInv.init (R := R) (V := V) hs' hF (fun a ha => (Finset.notMem_empty a ha).elim)
    (Finset.mem_insert_self _ _) hcur).proof_not_faults hsc

end RAV

end SSA
