module

public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Clauses.Peers.File
public import Silmaril.Logic.Lem.Recursion.Spine.Mutual.Adapter
public import Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # Two independent installations of the same polymorphic source -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Clauses.Peers.Automatic
open Core
open scoped Shallow
variable (isa : Bool)

def prepared := (Shallow.success (Standard.prepare (Probe.target isa) source.val) (by cases isa <;> lem_rfl)).val
def linked := source.link _ _ (Spine.Mutual.adapter (prepared isa)).hooks (by cases isa <;> lem_rfl)
def value (i : Fin 2) := (Shallow.value? (linked isa).development ["Demo", Probe.xs.get i] (exports.sig i).scheme).get
  (by obtain rfl | rfl := (show i = 0 ∨ i = 1 by omega) <;> cases isa <;> lem_rfl)

variable (δ : TyEnv 1)

theorem rows : Rows ((value isa 0).apply δ) ((value isa 1).apply δ) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> cases isa <;> lem_rfl

/-- Both declared names agree at all arguments, even at carriers
which the client never instantiates in its source. -/
theorem same (i : Fin 2) : (value isa i).apply δ = (exported isa i).apply δ := by
  let _ := (Probe.start isa).types
  let t : Table sig δ Id := fun x => (value isa x.1).apply δ x.2
  change env t i = env ((demand _).evalStructural (checked _) (Probe.start isa).runtime δ) i
  exact congrArg (fun f => env f i) ((rows_iff δ (Probe.start isa).runtime t).mp (rows isa δ))

end Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Clauses.Peers.Automatic
