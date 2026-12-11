module

public import Silmaril.Logic.Lem.Library.Strings.Make.Defs
import all Silmaril.Logic.Lem.Library.Strings.Make.Defs
import Silmaril.Proofs.Logic.Lem.Library.Strings.Occurrence

/-! # The actual conversion and specialization of the imported replication -/

namespace Silmaril.Logic.Lem.Library.Strings.Make.Proofs
open Core Shallow Elaboration Recursion.NatMatch.Examples Strings.Proofs.Occurrence
set_option maxRecDepth 40000

variable (isa : Bool)
private abbrev plan := (Replicate.project isa).prepared

-- Recover the monomorphic substitution from the stored application of
-- toString. Its scalar symbol was installed in the world of the List import.
private def args? (w : World) : Option Args := do
  arguments? (← refs? w ["String", "makeString"]) 0 .toString

private def args := (args? (linked isa).development.world).get (by cases isa <;> lem_rfl)

private def assign (δ : TyEnv 0) (σ : Args) : TyEnv 0 :=
  fun i => @Ty.denote _ (plan isa).types δ (σ i)

private def convert : List UInt8 → List UInt8 :=
  read (plan isa) (Replicate.project isa).development (.external .toString)
    (assign isa (assign isa Fin.elim0 (args isa)) Fin.elim0)

private theorem convert_eq : convert isa = id := read_eq _ _ _ _

private theorem read_make (n : Nat) (x : UInt8) :
    makeString isa n x = convert isa (Replicate.value isa (fun _ => ⟨UInt8, 0⟩) n x) := by
  cases isa <;> lem_rfl

public theorem make_eq (n : Nat) (x : UInt8) : makeString isa n x = List.replicate n x := by
  rw [read_make, convert_eq, Replicate.linked]; rfl

attribute [local irreducible] linked symbol

public theorem realized : (spec (linked isa).prepared.types).Realized (linked isa).development.world.frame := by
  refine realize (types_eq isa) (spec (linked isa).prepared.types) (symbol isa).symbol ?_ ?_
  · have k : (symbol isa).key = ["String", "makeString"] := by cases isa <;> lem_rfl
    exact (congrArg (linked isa).development.world.lookup k.symm).trans (symbol isa).found
  · exact funext fun n => funext (make_eq isa n)

end Silmaril.Logic.Lem.Library.Strings.Make.Proofs
