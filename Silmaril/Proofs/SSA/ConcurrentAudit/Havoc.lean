module

public import Silmaril.SSA.Krishnaswami.Par.GhostAlongHavoc.Thms
public import Silmaril.SSA.Krishnaswami.Par.GhostAlongTwo.Thms

/-! New ownership criterion for Neel Krishnaswami's *ssa-v2*, concurrent A5.
See `NOTICES/KrishnaswamiSSA`. -/

public section

universe u

namespace SSA.ConcurrentAudit.Proofs

open Nom SepAlg Machine

variable {A W T : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}} {X : T → Type u}
  [∀ t, Nominal A (X t)] [NomSepAlg A W]
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] {M : Machine A S W}
  {s t : T} {P : Fam A (X s) W} {Q : Fam A (X t) W} {h : W} {n : Finset A}

private theorem absent {Y : Type u} [Nominal A Y]
    (w1 : NomSepAlg.W1 A W) (dp : P.Determinate) (hp : supp P ⊆ n) (hh : supp h ⊆ n)
    (bad : ¬ ∃ x, h ∈ star (P.sat x) Set.univ) (k : X s → Tree (ghostSig A S X W).R Y)
    (c : Tree (ghostSig A S X W).R Y) :
    (M.withGhostT X).RefNom n ((exhaleT S s P).bind k) c h := by
  apply refNom_op_stay (a := exhA S s P) (by rw [ActSig.supp_act]; exact hp) hh
  intro _ _ _ x _ _ j st j'
  obtain ⟨p, mem, join, _⟩ := exhale_step_part w1 dp j st j'
  exact (bad ⟨x, p, _, mem, Set.mem_univ _, join_comm join⟩).elim

/-- Releasing a matching piece makes room to inhale again, even if its private
names have to be freshened. The empty frame already sees a successful exit. -/
private theorem refill_exits (he : M.Equivariant) (w1 : NomSepAlg.W1 A W) (w2 : NomSepAlg.W2 A W)
    (dq : Q.Determinate) (hq : supp Q ⊆ n) (pre : ∃ x, h ∈ star (Q.sat x) Set.univ) :
    ∃ o, (M.withGhostT X).AExitsTo (Env.triv A W) n
      ((exhaleT S t Q).bind fun _ => inhaleT S t Q) h .unit ∅ .unit o := by
  obtain ⟨x, p, r, mem, _, j⟩ := pre
  have first := step_exhale_of (M₀ := M) w1 dq (join_comm j) mem
  have st := first.op_bind (k := fun _ => inhaleT S t Q)
    (fun π f _ => supports_inhaleT hq π f) (Finset.disjoint_empty_left _)
  obtain ⟨o, ho⟩ := inhaleSet_nonempty w2 Q mem ⟨h, join_comm j⟩
  have ex : (M.withGhostT X).ExitsTo (inhaleT S t Q) r o :=
    exitsTo_op_iff.mpr ⟨_, withGhostT_step_inhale Q r, ho⟩
  obtain ⟨_, _, _, e, _⟩ := ex
  obtain ⟨B, y, k, e', _⟩ := e.avoiding (withGhostT_equivariant he) (n ∪ ∅)
  exact ⟨_, ∅ ∪ B, y, k,
    .step (join_emp h) st (join_emp r) (Finset.disjoint_empty_left _) e'.along_triv, rfl⟩

theorem havoc_absorb_iff (he : M.Equivariant) (hi : M.NoInvent) (w1 : NomSepAlg.W1 A W)
    (w2 : NomSepAlg.W2 A W) (ent : ∀ x p, p ∈ P.sat x → ∃ y, p ∈ Q.sat y)
    (dp : P.Determinate) (dq : Q.Determinate) (hp : supp P ⊆ n) (hq : supp Q ⊆ n)
    (hh : supp h ⊆ n) :
    (M.withGhostT X).AgreeNom n
      ((exhaleT S s P).bind fun _ => (inhaleT S s P).bind fun _ =>
        (exhaleT S t Q).bind fun _ => inhaleT S t Q)
      ((exhaleT S t Q).bind fun _ => inhaleT S t Q) h ↔
      ((∃ y, h ∈ star (Q.sat y) Set.univ) → ∃ x, h ∈ star (P.sat x) Set.univ) := by
  constructor
  · intro ag hqOwn
    obtain ⟨o, e⟩ := refill_exits he w1 w2 dq hq hqOwn
    obtain ⟨_, _, _, run, _⟩ := (agreeNom_iff.mp ag).2.exits (Env.triv A W) n .unit
      Finset.Subset.rfl (Env.triv_named n) (Env.triv_supports _ _) (Env.triv_fits _ _) _ _ _ e
    obtain ⟨_, _, _, _, _, x, _, _, _, _, j, st, j', _⟩ := run.of_op_bind (a := exhA S s P) rfl
    obtain ⟨p, mem, join, _⟩ := exhale_step_part w1 dp j st j'
    exact ⟨x, p, _, mem, Set.mem_univ _, join_comm join⟩
  · intro cond
    by_cases pre : ∃ x, h ∈ star (P.sat x) Set.univ
    · obtain ⟨_, own⟩ := pre
      exact agreeNom_havoc_absorb he hi w1 w2 ent dp dq hp hq hh own
    · exact agreeNom_iff.mpr ⟨absent w1 dp hp hh pre _ _, absent w1 dq hq hh (mt cond pre) _ _⟩

end SSA.ConcurrentAudit.Proofs
