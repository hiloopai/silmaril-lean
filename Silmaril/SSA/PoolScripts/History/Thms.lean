module

public import Silmaril.SSA.PoolScripts.History.Defs
public import Silmaril.SSA.PoolScripts.Runs.Thms
import Silmaril.Proofs.SSA.PoolScripts.History.Read

/-! Literal finite histories of script tests and ambient runs.
Original Silmaril proofs for Neel Krishnaswami's SC pools, Unif §4.15. -/

public section
namespace SSA.PoolScripts

universe u
open Nom Pool PoolTraces.History
open scoped ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A]
  [NomSepAlg A W] [Nominal A F] [Nominal A X]
  {w : Script A W F X} {D : Finset A} {allow : FinPerm A → Prop}
  {π ρ : FinPerm A} {n i : ℕ}

/-- Exactly the first `n` projected events occur, with the test's marks. -/
theorem Script.mem_history {e : Event (w.env D allow)} :
    e ∈ w.history D allow n ↔ ∃ i < n, w.readEvent D allow i = e := by
  simp only [Script.history, List.mem_map, List.mem_range]

omit [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A F] [Nominal A X] in
/-- Every original outside letter contributes one event. Sibling ticks drop out. -/
theorem mem_ambientHistory {E : Pool.Env A W F X} {es : ℕ → Option (PoolTraces.Letter E)} {e : Event E} :
    e ∈ ambientHistory es n ↔ ∃ i < n, ∃ a, es i = some a ∧ eventOf a = e := by
  simp only [ambientHistory, List.mem_filterMap, List.mem_range, Option.map_eq_some_iff]

variable {S : ActSig.{u}} [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S W} {sem : F → Set (Part A W F)} {E : Pool.Env A W F X}
  {s t : Core A S W F X} {xs : ℕ → Core A S W F X} {ps : ℕ → FinPerm A}

/-- Any run to this cursor reads the same word. One permutation for the
endpoint determines the entire prefix, even if the script continues. -/
theorem history_eq (hv : Visible w D) {l : List (Event (w.env D allow))}
    (h : Along M sem (w.env D allow) l (s.withEnv (w.atPos D 0)) (t.withEnv (π • w.atPos D n))) :
    (∀ j < n, w.active j) ∧ l = (w.history D allow n).map (Event.rename π) :=
  Proofs.history_eq hv h

/-- A reachable renamed cursor gives the specified history with the exact
pool and scheduler endpoint. There is no premise about reading future positions. -/
theorem reach_history_iff (hv : Visible w D) :
    (sys M sem (w.env D allow)).Reach (s.withEnv (w.atPos D 0)) (t.withEnv (π • w.atPos D n)) ↔
      Along M sem (w.env D allow) ((w.history D allow n).map (Event.rename π))
        (s.withEnv (w.atPos D 0)) (t.withEnv (π • w.atPos D n)) :=
  Proofs.reach_history_iff hv

/-- Reachability at a literal cursor is equivalent to reading its literal
word. This applies in particular to the equivariant test. -/
theorem reach_literal_iff (hv : Visible w D) :
    (sys M sem (w.env D allow)).Reach (s.withEnv (w.atPos D 0)) (t.withEnv (w.atPos D n)) ↔
      Along M sem (w.env D allow) (w.history D allow n)
        (s.withEnv (w.atPos D 0)) (t.withEnv (w.atPos D n)) :=
  Proofs.reach_literal_iff hv

/-- A prefix of a coherent play reads one consistently renamed history. -/
theorem Play.along (hp : Play M sem w D allow xs ps) (hv : Visible w D)
    (live : ∀ j < n, w.active j) :
    Along M sem (w.env D allow) ((w.history D allow n).map (Event.rename (ps n)))
      ((xs 0).withEnv (w.atPos D 0)) ((xs n).withEnv (ps n • w.atPos D n)) :=
  (reach_history_iff hv).mp (hp.reach live)

end SSA.PoolScripts
