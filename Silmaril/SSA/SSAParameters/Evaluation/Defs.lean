module

public import Silmaril.SSA.SSAParameters.Higher.Thms
public import Silmaril.SSA.SSANesting.Finite.Thms

/-! Finite scope checks and a call-by-value interpreter for saved labels. -/

@[expose] public section

namespace SSA.Parameters.Higher

variable {B C : Type} {d : Nat}

instance Expr.decName [DecidableEq B] {d : Nat} (e : Expr B C d) (x : Option B ⊕ B) :
    Decidable (x ∈ e.names) :=
  match e with
  | .const _ | .localVar _ => isFalse id
  | .label b => inferInstanceAs (Decidable (x = .inr b))
  | .param y => inferInstanceAs (Decidable (x = .inl y))
  | .app f a =>
      letI := decName f x
      letI := decName a x
      inferInstanceAs (Decidable (x ∈ f.names ∨ x ∈ a.names))
  | .tuple k t =>
      letI : ∀ i, Decidable (x ∈ (t i).names) := fun i => decName (t i) x
      inferInstanceAs (Decidable (∃ i : Fin k, x ∈ (t i).names))
  | .get v _ => decName v x
  | .let_ a t =>
      letI := decName a x
      letI := decName t x
      inferInstanceAs (Decidable (x ∈ a.names ∨ x ∈ t.names))

namespace Program

variable (P : Program B C)

instance [DecidableEq B] (n : Option B) (x : Option B ⊕ B) : Decidable (x ∈ P.names n) := by
  unfold names
  cases P.body n <;> dsimp <;> infer_instance

instance [DecidableEq B] (n x : Option B) : Decidable (x ∈ P.flow.use n) :=
  inferInstanceAs (Decidable (.inl x ∈ P.names n ∧ x ≠ n))
instance [DecidableEq B] (n x : Option B) : Decidable (x ∈ P.flow.bound n) :=
  inferInstanceAs (Decidable (x = n))
instance [DecidableEq B] (n : Option B) (b : B) : Decidable (b ∈ P.flow.jump n) :=
  inferInstanceAs (Decidable (.inr b ∈ P.names n))
instance (x : Option B) : Decidable (x ∈ P.flow.inp) := isFalse id
instance (b : B) : Decidable (b ∈ P.flow.exit) := isFalse id

def check [Fintype B] [DecidableEq B] : Bool := P.flow.checkNesting

instance [Fintype B] [DecidableEq B] (n x : Option B) : Decidable (x ∈ P.flow.live n) :=
  decidable_of_iff _ (Ord.Flow.mem_liveBlocks x n)

/-- A closure saves exactly the live environment. A saved value can itself be a closure. -/
inductive Value (P : Program B C) : Type
  | atom (c : C)
  | tuple (vs : List (Value P))
  | closure (b : B) (saved : {x // x ∈ P.flow.live (some b)} → Value P)

abbrev Env := Option B → Value P

variable [∀ n x, Decidable (x ∈ P.flow.live n)]

/-- The parameter gets the new argument. Unused slots are filled with the same value. -/
def resume {b : B} (saved : {x // x ∈ P.flow.live (some b)} → Value P) (arg : Value P) : P.Env :=
  fun x => if h : x ∈ P.flow.live (some b) then saved ⟨x, h⟩ else arg

/-- Fuel bounds evaluation depth. Failure includes insufficient fuel, an unset body,
a non-function in operator position or an invalid projection. Constants are opaque. -/
def eval {d : Nat} (fuel : Nat) (ρ : P.Env) (locals : Fin d → Value P) (e : Expr B C d) :
    Option (Value P) :=
  match fuel with
  | 0 => none
  | n + 1 => match e with
    | .const c => some (.atom c)
    | .param x => some (ρ x)
    | .localVar i => some (locals i)
    | .label b => some (.closure b (fun x => ρ x.1))
    | .app f a => do
        let .closure b saved ← eval n ρ locals f | none
        let arg ← eval n ρ locals a
        let body ← P.body (some b)
        eval n (P.resume saved arg) Fin.elim0 body
    | .tuple k t => do
        let vs ← (List.finRange k).mapM fun i => eval n ρ locals (t i)
        return .tuple vs
    | .get v i => do
        let .tuple vs ← eval n ρ locals v | none
        vs[i]?
    | .let_ a t => do
        let v ← eval n ρ locals a
        eval n ρ (Fin.cases v locals) t

def run (fuel : Nat) (arg : Value P) : Option (Value P) :=
  (P.body none).bind (P.eval fuel (fun _ => arg) Fin.elim0)

end Program

end SSA.Parameters.Higher
