module

public import Silmaril.SSA.NonblockingPaths.Defs

/-! # Equivalence of ordered paths and runs of the history observer -/

public section

universe u

namespace SSA.NonblockingPaths.Proofs

open Nom SepAlg Machine

variable {A W X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A X] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S W} {E : Env A W} {D B N : Finset A} {c d : Tree S.R X}
  {h h' : W} {q q' : E.Q} {path : List (Move E)}

theorem names_eq (r : Runs M E D c h q path B N d h' q') : names path = N := by
  induction r with
  | refl => rfl
  | step _ _ _ _ _ ih => exact ih
  | @move _ _ _ _ _ _ _ _ _ _ _ N _ _ _ _ _ _ _ ih => exact congrArg (N ∪ ·) ih

theorem forget (r : Runs M E D c h q path B N d h' q') : M.ARuns E D c h q B N d h' q' := by
  induction r with
  | refl => exact .refl _ _ _ _
  | step j st j' dis _ ih => exact .step j st j' dis ih
  | move m j dis dh _ ih => exact .move m j dis dh ih

theorem annotate (r : M.ARuns E D c h q B N d h' q') :
    ∃ path, Runs M E D c h q path B N d h' q' := by
  induction r with
  | refl => exact ⟨[], .refl _ _ _ _⟩
  | step j st j' dis _ ih =>
    obtain ⟨_, t⟩ := ih
    exact ⟨_, .step j st j' dis t⟩
  | move m j dis dh _ ih =>
    obtain ⟨_, t⟩ := ih
    exact ⟨_, .move m j dis dh t⟩

theorem record (r : Runs M E D c h q path B N d h' q') (past : List (Move E)) :
    M.ARuns (history E) D c h (q, past) B N d h' (q', past ++ path) := by
  induction r generalizing past with
  | refl => rw [List.append_nil]; exact .refl _ _ _ _
  | step j st j' dis _ ih => exact .step j st j' dis (ih past)
  | @move _ _ _ _ _ _ _ q₁ _ _ _ N _ b m j dis dh _ ih =>
    let e : Move E := ⟨N, b, q₁⟩
    have k := ih (past ++ [e])
    rw [List.append_assoc] at k
    exact .move (q' := (q₁, past ++ [e])) ⟨m, rfl⟩ j dis dh k

private theorem project {s t : (history E).Q} (r : M.ARuns (history E) D c h s B N d h' t) :
    ∃ path, Runs M E D c h s.1 path B N d h' t.1 ∧ t.2 = s.2 ++ path := by
  induction r with
  | refl => exact ⟨[], .refl _ _ _ _, (List.append_nil _).symm⟩
  | step j st j' dis _ ih =>
    obtain ⟨_, k, e⟩ := ih
    exact ⟨_, .step j st j' dis k, e⟩
  | move m j dis dh _ ih =>
    obtain ⟨_, k, e⟩ := ih
    rw [m.2, List.append_assoc] at e
    exact ⟨_, .move m.1 j dis dh k, e⟩

theorem runs_iff (past : List (Move E)) :
    Runs M E D c h q path B N d h' q' ↔
      M.ARuns (history E) D c h (q, past) B N d h' (q', past ++ path) := by
  refine ⟨fun r => record r past, fun r => ?_⟩
  obtain ⟨_, k, e⟩ := project r
  exact (List.append_cancel_left e).symm ▸ k

end SSA.NonblockingPaths.Proofs
