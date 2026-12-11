module

public import Silmaril.Logic.Lem.Recursion.Iteration.Thms
public import Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # One recursive source, a successful search and a divergent two-cycle -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Iteration.Examples
open Core
open scoped Shallow
set_option maxRecDepth 40000

def files := lem_files% ["toggle.lem" => "class (Accept 'a)
  val accept : 'a -> bool
end
val waitFor : forall 'a. Accept 'a => ('a -> 'a) -> 'a -> 'a
let rec waitFor f x = if accept x then x else waitFor f (f x)
declare {isabelle} termination_argument waitFor = automatic"]

def scheme : Scheme := ⟨1, .arr (.prod (.arr (.param 0) .bool) .bool) (iter (.param 0))⟩
def loop (p : Bool → Bool) : Loop Bool := ⟨p, Bool.not⟩
def cycle := loop (fun _ => false)

theorem diverges (x : Bool) : ¬cycle.Domain x := by
  rintro ⟨y, h⟩
  obtain ⟨_, _, bad⟩ := cycle.trace_iff.mp h
  cases bad

/-- No results to preserve, but the equation still constrains the two
states to receive the same value. -/
theorem cycle_solutions (g : Bool → Bool) : cycle.Solves g ↔ g true = g false :=
  ⟨fun h => h true, fun h x => by cases x <;> first | exact h | exact h.symm⟩

theorem arbitrary_fails : cycle.Completes id ∧ ¬cycle.Solves id :=
  ⟨fun x y h => (diverges x ⟨y, h⟩).elim, fun h => Bool.noConfusion ((cycle_solutions id).mp h)⟩

noncomputable section
variable (isa : Bool)

def target : Surface.Target := if isa then .isabelle else .hol
def project := files.standardWith (target isa) (some Lem.Standard.fullPredicates) (by cases isa <;> lem_rfl)
def value := (Shallow.value? (project isa).development ["Toggle", "waitFor"] scheme).get (by cases isa <;> lem_rfl)
def search (p : Bool → Bool) : Bool → Bool :=
  (value isa).apply (fun _ => ⟨Bool, false⟩) (p, true) Bool.not

def supply :=
  let q := Lem.Standard.fullPredicates (project isa).prepared.types
  ForallNat.ofModel q.val q.property

theorem search_eq (p : Bool → Bool) : search isa p = (loop p).complete (supply isa) (fun _ => false) := by
  cases isa <;> lem_rfl

theorem reaches : search isa id false = true := by
  rw [search_eq]
  exact (loop id).completes _ _ false true (.more rfl (.done rfl))

theorem misses (x : Bool) : search isa (fun _ => false) x = false := by
  rw [search_eq]
  exact cycle.complete_outside _ _ (diverges x)

end
end Silmaril.Logic.Lem.Recursion.Iteration.Examples
