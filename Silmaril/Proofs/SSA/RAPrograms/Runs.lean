module

public import Silmaril.Proofs.SSA.RAPrograms.Step

public section

namespace SSA.RAF.Program.Proofs

open Nom RAV
variable {l : Language} {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X] {D B : Finset A}
  {J K : Archive A} {m n : Mem A} {c f : Control l A X × RAV.Views A}
  {σ : Control l A X} {U V : RAV.Views A} {P : X → Heap A → Prop}

theorem compress_run (run : Reaches D c J f K) (h : Related D J m) (p : Paired J c.2 V) :
    ∃ E n V', RPoolReaches (l.machine A) (c.1, V) m (f.1, V') n ∧ Related E K n ∧ Paired K f.2 V' := by
  induction run generalizing V m with
  | refl => exact ⟨_, _, _, .refl _ _, h, p⟩
  | step st _ ih =>
    obtain ⟨_, _, move, r, q⟩ := compress_step h p st
    obtain ⟨_, _, _, tail, r', p'⟩ := ih r q
    exact ⟨_, _, _, .step move tail, r', p'⟩

private theorem expand_faults {i : ℕ} (run : RPoolFaultsIn (l.machine A) i c m)
    (h : Related D J m) (p : Paired J U c.2) : Faults D (c.1, U) J := by
  induction i generalizing D J m c U with
  | zero => exact ⟨_, _, .refl, (fault_here h p).mp run⟩
  | succ i ih =>
    obtain ⟨_, _, _, st, hd, rest⟩ := RPoolFaultsIn.avoid machine_equivariant run D
    obtain ⟨_, _, move, r, q⟩ := expand_step h p hd st
    obtain ⟨_, _, tail, fault⟩ := ih rest r q
    exact ⟨_, _, .step move tail, fault⟩

theorem faults_iff (h : Related D J m) (p : Paired J U V) :
    RPoolFaults (l.machine A) (σ, V) m ↔ Faults D (σ, U) J := by
  constructor
  · intro fault
    obtain ⟨_, run⟩ := fault.faultsIn
    exact expand_faults run h p
  · rintro ⟨_, _, run, fault⟩
    obtain ⟨_, _, _, tail, r, p'⟩ := compress_run run h p
    exact ⟨_, _, tail, (fault_here r p').mpr fault⟩

private theorem exits {x : X} (run : RPoolReaches (l.machine A) c m f n) (done : f.1.Done x) :
    ∃ B, RPoolExits (l.machine A) c m B x n := by
  induction run with
  | refl => exact ⟨_, .done done⟩
  | step st _ ih =>
    obtain ⟨_, end_⟩ := ih done
    exact ⟨_, .step st end_⟩

theorem return_of_archive (h : Related D J m) (p : Paired J U V)
    (ret : MayReturn D (σ, U) J P) : CompactReturn (σ, V) m P := by
  obtain ⟨_, _, x, w, run, done, rec, hp⟩ := ret
  obtain ⟨_, n, _, tail, r, _⟩ := compress_run run h p
  obtain ⟨B, finish⟩ := exits tail done
  have he : w = RAV.erase n := records_unique r rec
  exact ⟨B, x, n, finish, he ▸ hp⟩

/-- Move just the new names. The permutation fixes the entire current
configuration, so the permuted suffix still starts at a valid successor. -/
theorem freshen (st : RPoolStep (l.machine A) c m B f n) (D : Finset A) :
    ∃ π : FinPerm A, Disjoint (B.map π.toEmbedding) D ∧
      RPoolStep (l.machine A) c m (B.map π.toEmbedding) (π • f) (π • n) := by
  have hd : Disjoint B (supp (𝔸 := A) (c, m)) := by
    rw [supp_prod, supp_prod c.1 c.2]
    exact Finset.disjoint_union_right.mpr
      ⟨Finset.disjoint_union_right.mpr ⟨st.disjoint_st, st.disjoint_views⟩, st.disjoint_mem⟩
  obtain ⟨π, fixes, dis⟩ := exists_fresh_swap B (D ∪ supp (c, m))
  have he : π • (c, m) = (c, m) := smul_eq_of_fixes_supp fun a ha =>
    fixes a (fun hb => Finset.disjoint_left.mp hd hb ha)
      (fun hb => Finset.disjoint_left.mp dis hb (Finset.mem_union_right _ ha))
  obtain ⟨hc, hm⟩ := Prod.mk.inj he
  refine ⟨π, dis.mono_right Finset.subset_union_left, ?_⟩
  have hs := st.smul machine_equivariant π
  rwa [hc, hm] at hs

private theorem expand_return {x : X} {i : ℕ} (hinv : Invariant P)
    (run : RPoolExitsN (l.machine A) i c m B x n) (hp : P x (RAV.erase n))
    (h : Related D J m) (p : Paired J U c.2) : MayReturn D (c.1, U) J P := by
  induction i generalizing D B c J m n U x with
  | zero =>
    cases run with
    | done hd => exact ⟨_, _, _, _, .refl, hd, records_erase h, hp⟩
  | succ i ih =>
    cases run with
    | step st rest =>
      obtain ⟨π, hd, st'⟩ := freshen st D
      obtain ⟨_, _, move, r, q⟩ := expand_step h p hd st'
      have hp' : P (π • x) (RAV.erase (π • n)) := by rw [RAV.erase_smul]; exact hinv π _ _ hp
      obtain ⟨_, _, _, _, tail, done, he, hq⟩ := ih (rest.smul machine_equivariant π) hp' r q
      exact ⟨_, _, _, _, .step move tail, done, he, hq⟩

theorem returns_iff (h : Related D J m) (p : Paired J U V) (hi : Invariant P) :
    CompactReturn (σ, V) m P ↔ MayReturn D (σ, U) J P := by
  constructor
  · rintro ⟨_, _, _, run, hp⟩
    obtain ⟨_, ex⟩ := run.exitsN
    exact expand_return hi ex hp h p
  · exact return_of_archive h p

theorem safe_iff (h : Related D J m) (p : Paired J U V) :
    ¬ RPoolFaults (l.machine A) (σ, V) m ↔ ∀ f K, Reaches D (σ, U) J f K → ¬Fault f K := by
  rw [faults_iff h p]
  exact ⟨fun hn _ _ r bad => hn ⟨_, _, r, bad⟩, fun hn ⟨_, _, r, bad⟩ => hn _ _ r bad⟩

theorem outR_none_iff (h : Related D J m) (p : Paired J U V) :
    outR (l.machine A) (σ, V) m = none ↔ Faults D (σ, U) J := by
  rw [← faults_iff h p]
  by_cases hf : RPoolFaults (l.machine A) (σ, V) m <;> simp [outR, hf]

end SSA.RAF.Program.Proofs
