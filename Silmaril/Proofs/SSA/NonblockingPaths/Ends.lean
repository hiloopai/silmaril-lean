module

public import Silmaril.Proofs.SSA.NonblockingPaths.Runs

/-! # Projecting both disjuncts of the pinned completion predicate -/

public section

universe u

namespace SSA.NonblockingPaths.Proofs

open Nom SepAlg Machine

variable {A W X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A X] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S W} {E : Env A W} {D B N : Finset A} {c d : Tree S.R X}
  {h h' : W} {q q' : E.Q} {path : List (Move E)}

/-- Divergence takes only thread steps. It depends on the frame at the
last position, regardless of the observer's other states and moves. -/
private theorem div_frame {F : Env A W} {z : F.Q}
    (hdiv : M.ADiv E D c h q) (e : E.frame q = F.frame z) : M.ADiv F D c h z := by
  obtain ⟨I, init, next⟩ := hdiv
  refine ⟨fun s => s.2.2.2 = z ∧ I (s.1, s.2.1, s.2.2.1, q), ⟨rfl, init⟩, ?_⟩
  rintro ⟨G, d, v, t⟩ ⟨eq, hi⟩
  change t = z at eq
  subst t
  rcases next (G, d, v, q) hi with bot | ⟨⟨G', d', v', q'⟩, ⟨w, B, w', j, st, j', dis, he, hq⟩, hi'⟩
  · exact .inl bot
  · change q' = q at hq
    subst q'
    exact .inr ⟨(G', d', v', z), ⟨w, B, w', e ▸ j, st, e ▸ j', dis, he, rfl⟩, rfl, hi'⟩

theorem still_iff (past : List (Move E)) :
    M.ADiv (history E).still D c h (q, past) ↔ M.ADiv E.still D c h q :=
  ⟨fun d => div_frame d rfl, fun d => div_frame d rfl⟩

theorem forget_end (e : Ends M E D c h q path N q') : M.AEnds E D c h q q' := by
  rcases e with ⟨B, x, v, r⟩ | ⟨B, d, v, r, div⟩
  · exact .inl ⟨B, N, x, v, (forget r).exits rfl⟩
  · exact .inr ⟨B, N, d, v, forget r, div⟩

theorem ends_iff (past : List (Move E)) :
    Ends M E D c h q path N q' ↔
      names path = N ∧ M.AEnds (history E) D c h (q, past) (q', past ++ path) := by
  constructor
  · rintro (⟨B, x, v, r⟩ | ⟨B, d, v, r, div⟩)
    · exact ⟨names_eq r, .inl ⟨B, N, x, v, (record r past).exits rfl⟩⟩
    · exact ⟨names_eq r, .inr ⟨B, N, d, v, record r past, (still_iff _).mpr div⟩⟩
  · rintro ⟨rfl, ⟨B, N, x, v, ex⟩ | ⟨B, N, d, v, r, div⟩⟩
    · have k := (runs_iff past).mpr ex.runs
      rw [names_eq k]
      exact .inl ⟨B, x, v, k⟩
    · have k := (runs_iff past).mpr r
      rw [names_eq k]
      exact .inr ⟨B, d, v, k, (still_iff _).mp div⟩

end SSA.NonblockingPaths.Proofs
