module

public import Silmaril.SSA.RunCong.Closed.Adequacy.Thms

public section

namespace SSA.Pool.RunCong.Closed.Proofs

open Nom SepAlg
open scoped ProdAlg

universe u

variable {A W F X : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  [Nominal A F] [Nominal A X] {S : ActSig.{u}}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]

variable {M : Machine A S W} {sem : F → Set (Part A W F)}
  {Q : Finset A → Set (X × Part A W F)} {s D : Finset A} {w : W} {t : A}
  {c d : Tree (thrSigF A F S).R X} {p g : Part A W F} {τ : Tok A F}

omit [Nominal A F] in
theorem outPlus_iff {a b : Tree S.R X} (h : OutLe (M.out a w) (M.out b w)) :
    OutLe (M.outPlus a w) (M.outPlus b w) ↔ (M.Blocked a w → M.Blocked b w) := by
  obtain ⟨O, O', hl, hr, sub⟩ := h
  rw [Machine.outPlus, Machine.outPlus, hl, hr, Option.map_some, Option.map_some]
  constructor
  · rintro ⟨_, _, e, e', inc⟩ hb
    cases Option.some.inj e
    cases Option.some.inj e'
    rcases inc (Or.inr ⟨hb, rfl⟩) with ⟨_, _, impossible⟩ | ⟨hb', _⟩
    · cases impossible
    · exact hb'
  · intro transfer
    refine ⟨_, _, rfl, rfl, ?_⟩
    rintro _ (⟨r, hr, rfl⟩ | ⟨hb, rfl⟩)
    · exact Or.inl ⟨r, sub hr, rfl⟩
    · exact Or.inr ⟨transfer hb, rfl⟩

open Refinement.ClosedOutcomes
omit [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X] in
private theorem fit_right (fit : FitsAt sem (Cfg.closed t c p) g (w, τ))
    (d : Tree (thrSigF A F S).R X) : FitsAt sem (Cfg.closed t d p) g (w, τ) := by
  rw [Cfg.closed_eq_one] at fit ⊢
  exact fitsAt_one_iff.mp fit

variable (eqv : M.Equivariant) (le : LeRet M sem s c d p) (hs : s ⊆ D)
  (start : Start (Env.still X g) D Tbl.nil t p none .unit)
  (fit : FitsAt sem (Cfg.closed t c p) g (w, τ))

include eqv le hs start fit

theorem exits (ni : M.NoInvent) {r : Res A (X × W)}
    (h : M.withSched.ExitsTo (run (St.init c.forget)) w r) :
    M.withSched.ExitsTo (run (St.init d.forget)) w r := by
  obtain ⟨σ, x, p', w', τ', he, ho, hf, hr⟩ :=
    (exitsTo_closed_iff_ends_runs eqv le.valid hs start fit ni).mp h
  have sub := le.poolLeR_one (Env.still X g) hs start (stopOk_empty none) ⟨_, fit⟩
  exact (exitsTo_closed_iff_ends_runs eqv le.valid' hs start (fit_right fit d) ni).mpr
    ⟨σ, x, p', w', τ', sub.le.ends σ .unit he, ho, hf, hr⟩

theorem diverges (h : M.withSched.Diverges (run (St.init c.forget)) w) :
    M.withSched.Diverges (run (St.init d.forget)) w := by
  have sub := le.poolLeR_one (Env.still X g) hs start (stopOk_empty none) ⟨_, fit⟩
  exact (diverges_closed_iff_divAt_runs eqv le.valid' hs start (fit_right fit d)).mpr
    (sub.le.divAt .unit ((diverges_closed_iff_divAt_runs eqv le.valid hs start fit).mp h))

theorem blocked_iff :
    (M.withSched.Blocked (run (St.init c.forget)) w →
      M.withSched.Blocked (run (St.init d.forget)) w) ↔
    (ReachesEmpty M sem g D (Cfg.closed t c p) →
      StuckAt M sem (Env.still X g) D (Cfg.closed t d p) .unit .unit ∨
        ReachesEmpty M sem g D (Cfg.closed t d p)) := by
  have l := Refinement.SchedulerAdequacy.of_validRuns le.valid hs start fit
  have r := Refinement.SchedulerAdequacy.of_validRuns le.valid' hs start (fit_right fit d)
  rw [l.blocked_iff eqv, r.blocked_iff eqv]
  have sub := le.poolLeR_one (Env.still X g) hs start (stopOk_empty none) ⟨_, fit⟩
  exact ⟨fun h he => h (.inr he), fun h => Or.rec (fun hd => .inl (sub.stuck .unit hd)) h⟩

theorem out (ni : M.NoInvent) :
    OutLe (M.withSched.out (run (St.init c.forget)) w)
      (M.withSched.out (run (St.init d.forget)) w) := by
  have l := Refinement.SchedulerAdequacy.of_validRuns le.valid hs start fit
  have r := Refinement.SchedulerAdequacy.of_validRuns le.valid' hs start (fit_right fit d)
  refine ⟨_, _, out_eq_some (l.excludes_faults eqv), out_eq_some (r.excludes_faults eqv), ?_⟩
  rintro _ (⟨z, hz, rfl⟩ | ⟨hd, rfl⟩)
  · exact Or.inl ⟨z, exits eqv le hs start fit ni hz, rfl⟩
  · exact Or.inr ⟨diverges eqv le hs start fit hd, rfl⟩

end SSA.Pool.RunCong.Closed.Proofs
