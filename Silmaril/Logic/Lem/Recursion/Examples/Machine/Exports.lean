module

public import Silmaril.Logic.Lem.Recursion.Examples.Machine.Defs
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Standard.Carriers

/-! # Recover the original PPC functions and their dictionary prefixes -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Examples.Machine
open Core
open scoped Shallow
set_option maxRecDepth 60000

inductive Op
  | optMap | fix | pos | take
  deriving DecidableEq

def Op.name : Op → String
  | .optMap => "opt_map"
  | .fix => "fix"
  | .pos => "pos_in'"
  | .take => "take"

def Op.scheme : Op → Scheme
  | .optMap => ⟨2, optTy⟩
  | .fix => ⟨1, .arr .bool (Iteration.countdown state)⟩
  | .pos => ⟨1, .arr (Library.Lists.eqClass.dict elt) posTy⟩
  | .take => ⟨1, takeTy⟩

def Op.qualification : Op → Option Classes.Qualified
  | .fix => some fixSig
  | .pos => some posSig
  | _ => none

noncomputable section
variable (isa : Bool)

def inventory {t ss} (p : Standard.Linked t ss) :=
  Classes.Adapter.inventory (p.prepared.classes.readNotes (w := p.development.world) p.development.files.extension.rules_eq)
    (Elaboration.publicNames p.development.exports)

def resolve (o : Op) := Shallow.value? (project isa).development (key o.name) o.scheme

def Found (o : Op) : Prop :=
  (resolve isa o).map (·.key) = some (key o.name) ∧
  (inventory (project isa)).context.qualified.lookup (key o.name) = o.qualification

instance (o : Op) : Decidable (Found isa o) := by unfold Found; infer_instance

theorem found (o : Op) : Found isa o := by
  have ok : [Op.optMap, .fix, .pos, .take].all (fun x => decide (Found isa x)) = true := by cases isa <;> lem_rfl
  exact of_decide_eq_true (List.all_eq_true.mp ok o (by cases o <;> decide))

def value (o : Op) := (resolve isa o).get (by
  have h := congrArg Option.isSome (found isa o).1
  simpa using h)

theorem named (o : Op) : (value isa o).key = key o.name := by
  have h := (found isa o).1
  have e : some (value isa o) = resolve isa o := Option.some_get _
  rw [← e] at h
  exact Option.some.inj h

end
end Silmaril.Logic.Lem.Recursion.Examples.Machine
