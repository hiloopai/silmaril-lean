module

public import Silmaril.Semantics.MaurerWP.Defs

/-! Requirements may have different words, starting states and postconditions.
The index type can be empty or infinite. -/

@[expose] public section

namespace Silmaril.Semantics.MaurerWP

universe u v j
variable {α : Type u} {σ : Type v} {ι : Type j}

/-- An instruction and its *input* state, reached after a defined prefix.
On failing runs the first undefined pair is visited too. -/
def Visits (m : Model α σ) (w : List α) (s : σ) (a : α) (x : σ) : Prop :=
  ∃ p q, w = p ++ a :: q ∧ run m p s = some x

open Classical in
/-- Use the reference exactly where the predicate permits it. -/
noncomputable def restrict (m : Model α σ) (keep : α → σ → Prop) : Model α σ :=
  fun a x => if keep a x then m a x else none

/-- Make an instruction undefined at *every* state unless it is enabled. -/
noncomputable def mask (m : Model α σ) (enabled : α → Prop) : Model α σ :=
  restrict m (fun a _ => enabled a)

/-- A strict finite-word requirement, with an arbitrary final-state predicate. -/
structure Request (α : Type u) (σ : Type v) where
  word : List α
  start : σ
  post : σ → Prop

def Satisfies (m : Model α σ) (d : ι → Request α σ) : Prop :=
  ∀ i, wp m (d i).word (d i).post (d i).start

/-- Union of the instruction–state pairs visited by the required runs. -/
def footprint (m : Model α σ) (d : ι → Request α σ) (a : α) (x : σ) : Prop :=
  ∃ i, Visits m (d i).word (d i).start a x

/-- If the reference satisfies the requests, this is the least sufficient
submodel below it. -/
noncomputable def least (m : Model α σ) (d : ι → Request α σ) : Model α σ :=
  restrict m (footprint m d)

/-- Instructions occurring syntactically in at least one required word. -/
def used (d : ι → Request α σ) (a : α) : Prop :=
  ∃ i, a ∈ (d i).word

/-- Enumerate visited pairs in order, up to and including the first undefined pair. -/
def trace (m : Model α σ) : List α → σ → List (α × σ)
  | [], _ => []
  | a :: w, s => (a, s) :: match m a s with
    | none => []
    | some x => trace m w x

/-- Executable footprint restriction when the index list covers the requests.
Only pair equality is tested. Postconditions need no decision procedure. -/
def finiteLeast [DecidableEq α] [DecidableEq σ]
    (m : Model α σ) (d : ι → Request α σ) (indices : List ι) : Model α σ :=
  let pairs := indices.flatMap fun i => trace m (d i).word (d i).start
  fun a x => if (a, x) ∈ pairs then m a x else none

end Silmaril.Semantics.MaurerWP
