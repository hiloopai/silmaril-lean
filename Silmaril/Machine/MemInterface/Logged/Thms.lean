module

public import Silmaril.Machine.MemInterface.Logged.Defs
public import Silmaril.Machine.MemInterface.Supported.Thms
import Silmaril.Proofs.Machine.MemInterface.Logged.Execution

/-! # Erasing instrumentation, preserving prefixes and lifting handler steps -/

public section

namespace Silmaril.Machine.MemInterface.Logged

open CategoryTheory V2.Free V2.StepCat Supported

variable {I : Interface} {E A B : Type} (H : StepModel I)

theorem run_erase (p : FreeI I A) (s : H.State) (xs : List (Exchange I)) :
    Prod.map id Prod.fst (run (instrument H) p (s, xs)) = run H p s := by
  have h := run_translate (𝟙 I) (N := instrument H) (erase H) p (s, xs)
  rw [translate_id] at h
  exact h.symm

/-- The old prefix survives every terminal result, including failure. -/
theorem run_prefix (p : FreeI I A) (s : H.State) (xs : List (Exchange I)) :
    (run (instrument H) p (s, xs)).2.2 = xs ++ (run (instrument H) p (s, [])).2.2 := by
  simpa only [List.append_nil] using Proofs.Machine.MemInterface.Logged.run_append H p s xs []

/-- On failure and UB, neither the handler state nor its log is rolled back. -/
theorem run_andThen (p : FreeI I (Outcome E A)) (k : A → FreeI I (Outcome E B)) (s : H.State) :
    run H (andThen p k) s =
      match run H p s with
      | (.ok (.ok a), s') => run H (k a) s'
      | (.ok (.error e), s') => (.ok (.error e), s')
      | (.ub, s') => (.ub, s') := by
  induction p generalizing s with
  | ret a => rcases a with ⟨_ | _⟩ | _ <;> rfl
  | request c _ ih => exact ih (H.step s c).1 (H.step s c).2

theorem effects_append {Ev L : Type} (observe : Ev → Option L) (xs ys : List Ev) :
    effects observe (xs ++ ys) = effects observe xs ∪ effects observe ys := by
  ext l
  simp only [effects, Set.mem_ofPred_eq, List.filterMap_append, List.mem_append, Set.mem_union]

/-- A later failure cannot erase earlier successful accesses from the observation. -/
theorem effects_prefix {L : Type} (observe : Exchange I → Option L)
    (p : FreeI I A) (s : H.State) (xs : List (Exchange I)) :
    effects observe xs ⊆ effects observe (run (instrument H) p (s, xs)).2.2 := by
  rw [run_prefix, effects_append]
  exact Set.subset_union_left

namespace Interleaving

@[simp] theorem not_blocked_ret {Tid S : Type} (R : Handler I Tid S)
    (wait : Tid → I.Cmd → S → Prop) (t : Tid) (s : S) (a : A) :
    ¬Blocked R wait t s (.ret a) := id

/-- Lift a reply-preserving map at each cut, preserving the schedule and all residual trees. -/
theorem runs_map {Tid S T : Type} [DecidableEq Tid]
    {H : Handler I Tid S} {K : Handler I Tid T} (f : S → T)
    (h : ∀ t c s r s', H t c s r s' → K t c (f s) r (f s'))
    {x y : (Tid → FreeI I A) × S} {es}
    (path : Trace.Runs (Step H) x es y) :
    Trace.Runs (Step K) (x.1, f x.2) es (y.1, f y.2) :=
  Proofs.Machine.MemInterface.Logged.runs_map f h path

end Interleaving
end Silmaril.Machine.MemInterface.Logged
