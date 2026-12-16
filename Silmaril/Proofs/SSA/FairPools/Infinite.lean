module

public import Silmaril.SSA.FairPools.Defs
import Silmaril.Proofs.SSA.FairPools.Finite
import Silmaril.Proofs.SSA.FairPools.Realization
import Silmaril.Proofs.SSA.FairPools.Scheduling

/-!
# Divergent turns and infinite sequences of completed turns

New proofs for Neel Krishnaswami's *ssa-v2*, fork plan §4.2.
-/

public section
universe u
namespace SSA.FairPools.Proofs
open Nom

variable {A : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}} {W X : Type u}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [NomSepAlg A W] [Nominal A X]
  {M : Machine A S W} {s : St A S X} {w : W} {m : Mode} {c : St A S X × W}

theorem divergence : Diverges M m c ↔ ReachesBottom M c ∨ FairPath M m c := by
  constructor
  · rintro (⟨t, v, i, h, hd⟩ | ⟨p, a, h, ha⟩)
    · obtain ⟨hr, _, ht, he⟩ := selects.1 h
      rw [Machine.turn_diverges ht he hd] at ht
      exact Or.inl ⟨t, v, i, hr, ht⟩
    · exact Or.inr ⟨p, a, h, scheduled_fair ha⟩
  · rintro (⟨t, v, i, hr, ht⟩ | ⟨p, a, h, hf⟩)
    · refine Or.inl ⟨t, v, i, selects.2 ⟨hr, _, ht, t.enabledT_bot⟩, ?_⟩
      rw [turn_bot ht]
      exact M.withSched.diverges_bot
    · exact Or.inr ⟨p, a, h, fair_scheduled (fun n => (h.2 n).choose_spec.1) hf⟩

theorem erase (h : Diverges M m (s, w)) : M.PoolDiverges s w := by
  rcases divergence.1 h with h | ⟨p, a, h, _⟩
  · refine ⟨fun t v => ReachesBottom M (t, v), h, ?_⟩
    rintro t v ⟨u, z, i, hr, he⟩
    cases hr with
    | refl => exact Or.inl ⟨i, he⟩
    | step r hr => exact Or.inr ⟨_, _, _, r, u, z, i, hr, he⟩
  · refine ⟨fun t v => ∃ n, p n = (t,v), ⟨0, h.1⟩, ?_⟩
    rintro t v ⟨n, hn⟩
    obtain ⟨B, r⟩ := h.2 n
    rw [hn] at r
    exact Or.inr ⟨B, _, _, round_step r, n+1, rfl⟩

theorem bottom (m : Mode) (M : Machine A S W) (w : W) :
    let s := St.init (⊥ : Tree (thrSig A S).R X)
    Diverges M m (s, w) ∧ ¬ ∃ p a, Path M (s, w) p a := by
  intro s
  have ht : s.tree Thr.main = some ⊥ := St.tree_init_main ⟨∅, fun π _ => Tree.smul_bot π⟩
  refine ⟨divergence.2 (Or.inl ⟨s, w, Thr.main, .refl _ _, ht⟩), ?_⟩
  rintro ⟨p, a, hp, h⟩
  obtain ⟨B, he, _, ex⟩ := h 0
  rw [hp] at he ex
  cases e : a 0 with
  | inl i =>
    obtain ⟨_, ht', _⟩ := St.mem_enabled.1 he
    simp [e, s, St.init, St.tree_inl] at ht'
  | inr u =>
    have hm : a 0 = Thr.main := e
    rw [hm, turn_bot ht] at ex
    exact M.withSched.not_exits_bot ex

/-- Discarding unfair infinite schedules can remove only the inner none. -/
theorem out (hE : M.Equivariant) :
    runFair M m s w = (M.withSched.out (run s) w).map
      (fun O => {v ∈ O | v = none → ReachesBottom M (s,w) ∨ FairPath M m (s,w)}) := by
  have fault : Faults M m (s,w) ↔ M.withSched.Faults (run s) w :=
    faults.trans (Machine.faults_run_iff hE).symm
  unfold runFair Machine.out
  by_cases h : Faults M m (s,w)
  · rw [ite_eq_left h, ite_eq_left (fault.1 h)]
    rfl
  · rw [ite_eq_right h, ite_eq_right (fun hf => h (fault.2 hf)), Option.map_some]
    apply congrArg some
    ext v
    constructor
    · rintro (⟨B, x, w', ex, rfl⟩ | ⟨hd, rfl⟩)
      · exact ⟨Or.inl ⟨_, _, _, Machine.exits_of_poolExits (exits.1 ex), rfl⟩,
          fun e => (Option.some_ne_none _ e).elim⟩
      · exact ⟨Or.inr ⟨Machine.diverges_of_poolDiverges hE (erase hd), rfl⟩, fun _ => divergence.1 hd⟩
    · rintro ⟨⟨B, x, w', ex, rfl⟩ | ⟨hd, rfl⟩, hf⟩
      · obtain ⟨_, _, _, hx, e⟩ := Machine.poolExits_of_exits hE ex
        exact Or.inl ⟨_, _, _, exits.2 hx, congrArg some e⟩
      · exact Or.inr ⟨divergence.2 (hf rfl), rfl⟩

end SSA.FairPools.Proofs
