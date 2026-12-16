module

public import Silmaril.SSA.IndexedLambdaSSA.Nested.Script
import Silmaril.Proofs.SSA.IndexedLambdaSSA.Nested.Replay
import Silmaril.Proofs.SSA.IndexedLambdaSSA.Nested.Terminal

/-! # Exact histories in arbitrary stateful interpretations -/

@[expose] public section

namespace Silmaril.SSA.IndexedLambdaSSA.Nested.Trace

open Silmaril.Isotope LambdaSSA.Resumption Flat.Faults
open LambdaSSA.Semantics (Env)

universe u v w
variable {Φ : Type u} {α : Type v} {σ : Type w} {p : Profile}
  {I : Φ → Value α → σ → Value α → σ → Prop} {state : Nat → σ}
  {F : Φ → Value α → σ → σ → Prop} {D : Φ → Value α → σ → Prop}
  {xs : Script Φ α} {env : Env α} {r : Region p Φ} {n i j : Nat} {a b : Control α Φ}

theorem Admits.step (ok : Admits I xs state) (h : Step (replay xs) a i b j) :
    Step I a (state i) b (state j) :=
  Proofs.SSA.IndexedLambdaSSA.Nested.Trace.project_step ok h

theorem Admits.run (ok : Admits I xs state) (h : Run (replay xs) a i b j) :
    Run I a (state i) b (state j) := by
  induction h with
  | refl => exact .refl
  | head step _ ih => exact .head (ok.step step) ih

theorem Admits.forever (ok : Admits I xs state) (h : Forever (replay xs) a i) :
    Forever I a (state i) := by
  obtain ⟨c, m, hc, hm, path⟩ := h
  exact ⟨c, state ∘ m, hc, congrArg state hm, fun k => ok.step (path k)⟩

theorem consumes_iff : Consumes xs env r n ↔ ∃ c, Run (replay xs) (startRegion env r.expand) 0 c n :=
  Proofs.SSA.IndexedLambdaSSA.Nested.Trace.consumes_iff

/-- The right hand side uses one machine path for *all* positions.
Only replay with the specified replies is deterministic. -/
theorem productive_iff : (∀ n, Consumes xs env r n) ↔ Productive xs (startRegion env r.expand) :=
  Proofs.SSA.IndexedLambdaSSA.Nested.Trace.productive_iff

theorem silent_iff (endRow : xs n = none) :
    (Consumes xs env r n ∧ (execute xs env r).diverges 0) ↔
      ∃ c, Run (replay xs) (startRegion env r.expand) 0 c n ∧ Spins c :=
  Proofs.SSA.IndexedLambdaSSA.Nested.Trace.silent_iff endRow

theorem stuck_iff (endRow : xs n = none) :
    (Consumes xs env r n ∧ ¬(execute xs env r).diverges 0 ∧
      (∀ j v, ¬(execute xs env r).returns 0 (j, v) n) ∧ (∀ f x, ¬Offers (replay xs) env r 0 f x n)) ↔
      ∃ c, Run (replay xs) (startRegion env r.expand) 0 c n ∧ Stuck c :=
  Proofs.SSA.IndexedLambdaSSA.Nested.Trace.stuck_iff endRow

/-- A pending invocation is observable even if it also admits replies. -/
inductive CallEnd (σ : Type w)
  | pending
  | blocked
  | fault (after : σ)
  | divergent

inductive Endpoint (Φ : Type u) (α : Type v) (σ : Type w)
  | ret (label : Nat) (v : Value α)
  | call (f : Φ) (arg : Value α) (why : CallEnd σ)
  | silent
  | stuck

/-- Only state positions through the last boundary of a finite history
are inspected. An infinite history specifies every reply. -/
inductive Observation (Φ : Type u) (α : Type v) (σ : Type w)
  | finite (state : Nat → σ) (xs : List (Exchange Φ α)) (last : Endpoint Φ α σ)
  | infinite (state : Nat → σ) (xs : Nat → Exchange Φ α)

variable (I F D)

/-- Test the *original* model. Running out of prescribed replies
does not imply that the primitive is blocked. -/
def allowed (f : Φ) (x : Value α) (s : σ) : CallEnd σ → Prop
  | .pending => True
  | .blocked => Blocked I F D f x s
  | .fault t => F f x s t
  | .divergent => D f x s

def written (env : Env α) (r : Region p Φ) : Observation Φ α σ → Prop
  | .infinite state xs => Admits I (infinite xs) state ∧ ∀ n, Consumes (infinite xs) env r n
  | .finite state xs last =>
    let n := xs.length
    let tape := finite xs
    let result := execute tape env r
    Admits I tape state ∧ match last with
    | .ret j v => result.returns 0 (j, v) n
    | .call f x why => Offers (replay tape) env r 0 f x n ∧ allowed I F D f x (state n) why
    | .silent => Consumes tape env r n ∧ result.diverges 0
    | .stuck => Consumes tape env r n ∧ ¬result.diverges 0 ∧
        (∀ j v, ¬result.returns 0 (j, v) n) ∧ (∀ f x, ¬Offers (replay tape) env r 0 f x n)

def binary (env : Env α) (r : LambdaSSA.Region Φ) : Observation Φ α σ → Prop
  | .infinite state xs => Admits I (infinite xs) state ∧ Productive (infinite xs) (startRegion env r)
  | .finite state xs last =>
    let n := xs.length
    let tape := finite xs
    let reach := fun c => Run (replay tape) (startRegion env r) 0 c n
    Admits I tape state ∧ match last with
    | .ret j v => reach (doneRegion j v)
    | .call f x why => Requests (replay tape) env r 0 f x n ∧ allowed I F D f x (state n) why
    | .silent => ∃ c, reach c ∧ Spins c
    | .stuck => ∃ c, reach c ∧ Stuck c

theorem finite_end (xs : List (Exchange Φ α)) : finite xs xs.length = none := by simp [finite]

variable (env r)

theorem finite_iff (s : Nat → σ) (l : List (Exchange Φ α)) (z : Endpoint Φ α σ) :
    written I F D env r (.finite s l z) ↔ binary I F D env r.expand (.finite s l z) := by
  cases z <;> apply and_congr Iff.rfl
  all_goals first | exact run_iff | exact and_congr offers_iff Iff.rfl
                  | exact silent_iff (finite_end l) | exact stuck_iff (finite_end l)

/-- Exact validation with a common history, including all intermediate
states and the state *after* a primitive fault. -/
theorem lower_iff (o : Observation Φ α σ) : written I F D env r o ↔ binary I F D env r.expand o := by
  cases o with
  | finite => exact finite_iff I F D env r _ _ _
  | infinite => exact and_congr Iff.rfl productive_iff

theorem quote_iff (p : Profile) (c : LambdaSSA.Region Φ) (o : Observation Φ α σ) :
    written I F D env (Region.quote p c) o ↔ binary I F D env c o := by
  rw [lower_iff, Region.expand_quote]

theorem candidate_iff (c : LambdaSSA.Region Φ) :
    written I F D env r = binary I F D env c ↔ binary I F D env r.expand = binary I F D env c := by
  rw [funext fun o => propext (lower_iff I F D env r o)]

end Silmaril.SSA.IndexedLambdaSSA.Nested.Trace
