module

public import Silmaril.Proofs.SSA.RADKL.Execution

/-! Compare nominal exact outcomes and the existing view order separately.
The only coordinate of the store that can vary is the reader's view cell. -/

@[expose] public section

namespace SSA.RADKL.Proofs

open Nom Machine Silmaril.SSA.RAMovingFrame

variable {n : ℕ} {V X : Type} [Nominal ℕ V] [Nominal ℕ X]
  {μ : Mem n V} {a b d : View n} {c : Tick n} {h l u : RA.WStore ℕ V}
  {p q : Code n V X} {r : X}

private theorem empty_exit (hit : (raW ℕ V).ExitsTo (lower p) h (Res.mk ∅ (r, l)))
    (rep : Represents c μ a h) : (raW ℕ V).Exits (lower p) h ∅ r l := by
  obtain ⟨B, t, k, run, eq⟩ := hit
  obtain ⟨rfl, _⟩ := decode rep run
  cases (Res.eq_of_mk_eq_mk_empty eq).1
  exact run

theorem refAt_iff [Finite V] (rep : Represents c μ a h) :
    (raW ℕ V).RefAt (lower p) (lower q) h ↔ ∀ b r, Eval μ p a b r → Eval μ q a b r := by
  constructor
  · intro ref b r ev
    obtain ⟨l, run, rb, _⟩ := realize rep ev
    have hit := (ref.resolve_left (safe q rep).1).2.1 _ ⟨∅, r, l, run, rfl⟩
    obtain ⟨_, d, ev', rd, _⟩ := decode rep (empty_exit hit rep)
    rwa [equal_view rd rb] at ev'
  · intro matchRun
    refine .inr ⟨(safe p rep).1, ?_, fun dv => ((safe p rep).2 dv).elim⟩
    rintro _ ⟨B, r, l, run, rfl⟩
    obtain ⟨rfl, b, ev, rb, keep⟩ := decode rep run
    exact ⟨∅, r, l, (exits_iff rep).mpr ⟨rfl, b, matchRun _ _ ev, rb, keep⟩, rfl⟩

private theorem logs_iff (rb : Represents c μ b l) (rd : Represents c μ d u)
    (k₁ : Unchanged n h l) (k₂ : Unchanged n h u) : Logs false l u ↔ d ≤ b := by
  constructor
  · rintro ⟨C, plain, tracks⟩
    have e := tracks n
    rw [rb.reader, rd.reader] at e
    cases e with
    | view _ behind =>
      exact (encode_le rb.ranks rd.down rb.down).mp fun j => by
        simpa only [plain rfl] using (behind j).1
  · intro le
    refine ⟨unshifted (fun _ => True), fun _ _ _ => rfl, fun j => ?_⟩
    by_cases ne : j = n
    · subst j
      rw [rb.reader, rd.reader]
      exact .view (fun _ => rfl) fun i =>
        ⟨(encode_le rb.ranks rd.down rb.down).mpr le i, fun no => (no trivial).elim⟩
    · rw [k₁ j ne, k₂ j ne]
      exact tracks_refl _ _ j

theorem logRefAt_iff [Finite V] (rep : Represents c μ a h) :
    LogRefAt false (lower p) (lower q) h ↔
      ∀ b r, Eval μ p a b r → ∃ d, Eval μ q a d r ∧ d ≤ b := by
  constructor
  · intro ref b r ev
    obtain ⟨l, run, rb, keep⟩ := realize rep ev
    obtain ⟨t, hit, cmp⟩ := (ref.resolve_left (safe q rep).1).2.1 _ ⟨∅, r, l, run, rfl⟩
    obtain ⟨u, rfl, logs⟩ := logOrder_rep cmp
    obtain ⟨_, d, ev', rd, same⟩ := decode rep (empty_exit hit rep)
    exact ⟨d, ev', (logs_iff rb rd keep same).mp logs⟩
  · intro matchRun
    refine .inr ⟨(safe p rep).1, ?_, fun dv => ((safe p rep).2 dv).elim⟩
    rintro _ ⟨B, r, l, run, rfl⟩
    obtain ⟨rfl, b, ev, rb, keep⟩ := decode rep run
    obtain ⟨d, ev', le⟩ := matchRun _ _ ev
    obtain ⟨u, run', rd, same⟩ := realize rep ev'
    exact ⟨_, ⟨∅, r, u, run', rfl⟩, ∅, r, l, u, rfl, rfl, (logs_iff rb rd keep same).mpr le⟩

theorem included_iff_log [Finite V] : Included p q ↔
    ∀ h ∈ compatible n V, LogRefAt false (lower p) (lower q) h := by
  constructor
  · rintro inc h ⟨c, μ, a, rep⟩
    exact (logRefAt_iff rep).mpr fun b r => included_iff.mp inc μ a b r rep.valid rep.down
  · intro ref
    apply included_iff.mpr
    intro μ a b r hm ha ev
    obtain ⟨h, rep⟩ := represents_exists hm ha (ranks_rank μ)
    exact (logRefAt_iff rep).mp (ref h ⟨_, _, _, rep⟩) b r ev

theorem refines_iff [Finite V] :
    (raW ℕ V).Refines (lower p) (lower q) (compatible n V) ↔
      ∀ μ a b r, ValidMem μ → Down μ a → Eval μ p a b r → Eval μ q a b r := by
  constructor
  · intro ref μ a b r hm ha ev
    obtain ⟨h, rep⟩ := represents_exists hm ha (ranks_rank μ)
    exact (refAt_iff rep).mp (ref h ⟨_, _, _, rep⟩ _ _ (SepAlg.join_emp h)) b r ev
  · rintro sim h ⟨_, μ, a, rep⟩ g w j
    exact (refAt_iff (frame rep j)).mpr fun b r => sim μ a b r rep.valid rep.down

theorem reuse_read [Finite V] (i : Fin n) (f : V → V → Code n V X) :
    (raW ℕ V).Refines (lower (.ask i fun v => f v v))
      (lower (.ask i fun v => .ask i (f v))) (compatible n V) := by
  apply refines_iff.mpr
  intro μ a b r _ _ ev
  cases ev with
  | ask m hit key can next =>
    refine .ask m hit key can (.ask m hit key ?_ ?_)
    · subst i
      exact max_le can le_rfl
    · rwa [sup_assoc, sup_idem]

theorem along_refAt [Finite V] (rep : Represents c μ a h)
    (ref : (raW ℕ V).RefAlong (lower p) (lower q) h) :
    (raW ℕ V).RefAt (lower p) (lower q) h := by
  obtain ⟨s, hs⟩ := supported p
  obtain ⟨t, ht⟩ := supported q
  have fixed := along_refines (s := s ∪ t) (hs.mono (Finset.coe_subset.mpr Finset.subset_union_left))
    (ht.mono (Finset.coe_subset.mpr Finset.subset_union_right)) (safe p rep).1 ref
  exact fixed h rfl _ _ (SepAlg.join_emp h)

end SSA.RADKL.Proofs
