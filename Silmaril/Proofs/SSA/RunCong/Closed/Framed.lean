module

public import Silmaril.SSA.RunCong.Closed.Transfer.Thms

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

variable {h f : W}

omit [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] in
private theorem named_join (c : Tree (thrSigF A F S).R X) (s : Finset A) (hj : Join h f w) :
    ∃ (t : A) (D : Finset A), s ⊆ D ∧
      Start (Env.still X ((f, emp) : Part A W F)) D Tbl.nil t (h, emp) none .unit ∧
      FitsAt sem (Cfg.closed t c (h, emp)) (f, emp) (w, emp) := by
  obtain ⟨t, _⟩ := Infinite.exists_notMem_finset s
  let D := insert t (s ∪ supp ((f, emp) : Part A W F) ∪ supp ((h, emp) : Part A W F))
  refine ⟨t, D, ?_, start_still ?_ (Finset.mem_insert_self _ _) ?_, fitsAt_closed ⟨hj, join_emp _⟩⟩
  all_goals intro a ha; simp [D, ha]

theorem not_faults_closed (eqv : M.Equivariant) (hv : ValidRuns M sem Q (fun _ => ∅) s c (h, emp))
    (hj : Join h f w) : ¬ M.withSched.Faults (run (St.init c.forget)) w := by
  obtain ⟨t, D, hs, start, fit⟩ := named_join (sem := sem) c s hj
  exact (Refinement.SchedulerAdequacy.of_validRuns hv hs start fit).excludes_faults eqv

theorem out_closed (eqv : M.Equivariant) (ni : M.NoInvent)
    (le : LeRet M sem s c d (h, emp)) (hj : Join h f w) :
    OutLe (M.withSched.out (run (St.init c.forget)) w)
      (M.withSched.out (run (St.init d.forget)) w) := by
  obtain ⟨t, D, hs, start, fit⟩ := named_join (sem := sem) c s hj
  exact LeRet.out_at_runs eqv le hs start fit ni

theorem outPlus_closed (eqv : M.Equivariant) (ni : M.NoInvent) (h0 : ∀ a w, M.step a w ≠ some ∅)
    (le : LeRet M sem s c d (h, emp)) (hj : Join h f w) :
    OutLe (M.withSched.outPlus (run (St.init c.forget)) w)
      (M.withSched.outPlus (run (St.init d.forget)) w) := by
  obtain ⟨t, D, hs, start, fit⟩ := named_join (sem := sem) c s hj
  exact LeRet.outPlus_at_runs eqv le hs start fit ni h0

theorem antisymm {α : Type u} {l r : Option (Set α)} (lr : OutLe l r) (rl : OutLe r l) : l = r := by
  obtain ⟨O, O', rfl, rfl, h⟩ := lr
  obtain ⟨_, _, e, e', h'⟩ := rl
  cases Option.some.inj e
  cases Option.some.inj e'
  exact congrArg some (Set.Subset.antisymm h h')

end SSA.Pool.RunCong.Closed.Proofs
