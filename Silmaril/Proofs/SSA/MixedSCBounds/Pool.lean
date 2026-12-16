module

public import Silmaril.SSA.MixedSCBounds.Lower.Thms
public import Silmaril.SSA.KrishnaswamiDec16.RA.Out.Thms
public import Silmaril.SSA.Krishnaswami9BA.RA.Sched.Thms

public section
namespace Silmaril.Proofs.SSA.MixedSCBounds
open Silmaril.SSA.MixedSCBounds
open _root_.SSA SSA.Nom SSA.RAV

namespace Below

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{0}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {M : Machine 𝔸 S (Heap 𝔸)} {N : Machine 𝔸 (S.withView 𝔸) (Mem 𝔸)}
  (low : Below M N) {X : Type} [Nominal 𝔸 X] {σ τ : St 𝔸 S X} {𝒱 : Views 𝔸}
  {m : Mem 𝔸} {h' : Heap 𝔸} {B : Finset 𝔸}

include low

theorem poolFault (h : M.PoolFault σ (erase m)) : RPoolFault N (σ, 𝒱) m := by
  cases h with
  | base ht hf => exact .base ht (low.fault _ _ _ _ hf)
  | join ht hf => exact .join ht hf
  | detach ht hf => exact .detach ht hf
  | acquire ht hf => exact .acquire ht hf
  | release ht hf => exact .release ht hf
  | destroy ht hf => exact .destroy ht hf

/-- Literal step lifting. Private names must avoid the additional
support forgotten by SC. The scheduler retains all lock states. -/
theorem step (hn : ¬ RPoolFault N (σ, 𝒱) m) (hs : M.PoolStep σ (erase m) B τ h')
    (hd : Disjoint B (supp 𝒱 ∪ supp m)) :
    ∃ 𝒰 m', RPoolStep N (σ, 𝒱) m B (τ, 𝒰) m' ∧ erase m' = h' := by
  have dv := hd.mono_right Finset.subset_union_left
  have dm := hd.mono_right Finset.subset_union_right
  cases hs with
  | @base i k v κ _ _ _ b ht ha hs =>
    obtain ⟨U, n, he, eq⟩ := low.lift k v (𝒱.view i) m (fun hf => hn (.base ht hf))
      B b h' ha (hs.mono_right (supp_arg_subset ht)) (dv.mono_right (𝒱.supp_view_subset i)) dm
    exact ⟨_, n, .base ht he hs dv, eq⟩
  | fork ht hσ _ =>
    exact ⟨_, m, .fork ht hσ (Finset.disjoint_singleton_left.mp dv) (Finset.disjoint_singleton_left.mp dm), rfl⟩
  | newlock ht hσ _ =>
    exact ⟨_, m, .newlock ht hσ (Finset.disjoint_singleton_left.mp dv) (Finset.disjoint_singleton_left.mp dm), rfl⟩
  | join ht h => exact ⟨_, m, .join ht h, rfl⟩
  | detach ht h => exact ⟨_, m, .detach ht h, rfl⟩
  | acquire ht h => exact ⟨_, m, .acquire ht h, rfl⟩
  | release ht h => exact ⟨_, m, .release ht h, rfl⟩
  | destroy ht h => exact ⟨_, m, .destroy ht h, rfl⟩

variable (he : M.Equivariant)
include he

/-- Preserve the entire nominal exit: result and final heap together.
No hypothesis about freshness of the given SC run is needed. -/
theorem exits (hn : ¬ RPoolFaults N (σ, 𝒱) m) {x : X} (h : M.PoolExits σ (erase m) B x h') :
    ∃ C y U n, RPoolExitsV N (σ, 𝒱) m C y U n ∧ Res.mk B (x, h') = Res.mk C (y, erase n) := by
  let R (s : St 𝔸 S X) (w : Heap 𝔸) (c : (St 𝔸 S X × Views 𝔸) × Mem 𝔸) :=
    s = c.1.1 ∧ w = erase c.2 ∧ ¬ RPoolFaults N c.1 c.2
  obtain ⟨C, y, _, _, c, hc, ⟨rfl, rfl, _⟩, hd, eq⟩ := h.chain he R
    (fun c => supp c.1.2 ∪ supp c.2) (fun c D c' => RPoolStep N c.1 c.2 D c'.1 c'.2)
    (by
      rintro _ _ ⟨⟨s, vs⟩, w⟩ D t z ⟨rfl, rfl, hn⟩ hs hf
      obtain ⟨us, n, hr, rfl⟩ := step low (not_fault_of_not_faults hn) hs hf
      exact ⟨((t, us), n), hr, rfl, rfl, not_faults_step hn hr⟩)
    (a := ((σ, 𝒱), m)) ⟨rfl, rfl, hn⟩
  obtain ⟨U, hx⟩ := (rpoolExits_of_chain hc hd).exitsV
  exact ⟨C, y, U, c.2, hx, eq⟩

theorem diverges (hn : ¬ RPoolFaults N (σ, 𝒱) m) (h : M.PoolDiverges σ (erase m)) :
    RPoolDiverges N (σ, 𝒱) m := by
  refine ⟨fun c n => ¬ RPoolFaults N c n ∧ M.withSched.Diverges (run c.1) (erase n),
    ⟨hn, Machine.diverges_of_poolDiverges he h⟩, ?_⟩
  rintro ⟨s, vs⟩ n ⟨hs, hx⟩
  rcases Machine.diverges_run_step he hx (supp vs ∪ supp n) with hb | ⟨B, t, z, ha, hf, hz⟩
  · exact .inl hb
  · obtain ⟨us, n', hr, rfl⟩ := step low (not_fault_of_not_faults hs) ha hf
    exact .inr ⟨B, _, n', hr, not_faults_step hs hr, hz⟩

private theorem reaches_perm {w : Heap 𝔸} (h : M.PoolReaches σ w τ h') :
    ∀ (π : FinPerm 𝔸) (vs : Views 𝔸) (n : Mem 𝔸), π • w = erase n → ¬ RPoolFaults N (π • σ, vs) n →
      ∃ (ρ : FinPerm 𝔸) (us : Views 𝔸) (z : Mem 𝔸), RPoolReaches N (π • σ, vs) n (ρ • τ, us) z ∧ ρ • h' = erase z := by
  induction h with
  | refl => exact fun π vs n eq _ => ⟨π, vs, n, .refl .., eq⟩
  | step hs _ ih =>
    intro π vs n eq hn
    have hπ := hs.smul he π
    rw [eq] at hπ
    obtain ⟨ρ, fix, avoid⟩ := exists_fresh_perm _ _ (supp vs ∪ supp n)
      (Finset.disjoint_union_right.mpr ⟨hπ.disjoint_st, hπ.disjoint_w⟩)
    have hρ := hπ.smul he ρ
    rw [smul_eq_of_fixes_supp (fun a ha => fix a (Finset.mem_union_left _ ha)),
      smul_eq_of_fixes_supp (fun a ha => fix a (Finset.mem_union_right _ ha)),
      ← mul_smul, ← mul_smul] at hρ
    obtain ⟨us, z, hr, ez⟩ := step low (not_fault_of_not_faults hn) hρ avoid
    obtain ⟨η, us', z', ht, ez'⟩ := ih (ρ * π) us z ez.symm (not_faults_step hn hr)
    exact ⟨η, us', z', .step hr ht, ez'⟩

/-- A finite SC endpoint can be reached up to simultaneous renaming
of the scheduler (including locks) and the heap. -/
theorem reaches (hn : ¬ RPoolFaults N (σ, 𝒱) m) (h : M.PoolReaches σ (erase m) τ h') :
    ∃ (π : FinPerm 𝔸) (us : Views 𝔸) (z : Mem 𝔸), RPoolReaches N (σ, 𝒱) m (π • τ, us) z ∧ π • h' = erase z := by
  simpa only [one_smul] using reaches_perm low he h 1 𝒱 m (one_smul _ _) (by rwa [one_smul])

theorem not_faults (hn : ¬ RPoolFaults N (σ, 𝒱) m) : ¬ M.PoolFaults σ (erase m) := by
  rintro ⟨τ, w, hr, hf⟩
  obtain ⟨π, us, z, hs, ez⟩ := reaches low he hn hr
  exact hn ⟨_, _, hs, poolFault low (𝒱 := us) (ez ▸ hf.smul he π)⟩

/-- With nonblocking base actions only an unfinished scheduler with
no enabled thread can be stuck. Such a deadlock lifts as well. -/
theorem deadlocks (hb : ∀ a w, M.step a w ≠ some ∅) (hn : ¬ RPoolFaults N (σ, 𝒱) m)
    (h : M.PoolDeadlocks σ (erase m)) : RPoolDeadlocks9BA N (σ, 𝒱) m := by
  obtain ⟨τ, w, hr, hs⟩ := h
  rcases hs with ⟨hd, hi⟩ | ⟨_, _, _, _, _, he⟩
  · obtain ⟨π, us, z, ht, _⟩ := reaches low he hn hr
    refine ⟨_, _, ht, .inl ⟨?_, ?_⟩⟩
    · rintro ⟨x, hx⟩
      exact hd ⟨π⁻¹ • x, (St.done_smul (π := π)).mp (by rwa [smul_inv_smul])⟩
    · intro i hx
      exact hi (π⁻¹ • i) ((St.enabled_smul (π := π)).mp (by rwa [smul_inv_smul]))
  · exact (hb _ _ he).elim

end Below

end Silmaril.Proofs.SSA.MixedSCBounds
