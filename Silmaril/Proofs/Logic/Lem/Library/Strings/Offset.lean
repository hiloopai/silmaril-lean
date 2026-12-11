module

public import Silmaril.Logic.Lem.Library.Strings.Offset.Defs
import all Silmaril.Logic.Lem.Library.Strings.Offset.Defs
import Silmaril.Proofs.Logic.Lem.Library.Strings.Occurrence

/-! # Specialization of the live List_extra binding at the byte type -/

namespace Silmaril.Logic.Lem.Library.Strings.Offset.Proofs
open Core Shallow Elaboration Recursion.Spine Lists

set_option maxRecDepth 60000
noncomputable section
attribute [local irreducible] Index.project Index.origin Index.linked checked symbol

variable (isa : Bool) (b : Index.IndexBody isa)

open Strings.Proofs.Occurrence
-- The two substitutions are different. The second occurrence is the
-- monomorphic conversion installed over the final List world.
private def args? (w : World) : Option Args := do
  arguments? (← refs? w ["String_extra", "nth"]) 1 .toCharList

private def args := (args? (checked isa b).val.world).get (by cases isa <;> lem_rfl)
private abbrev plan := (Index.project isa).prepared
private def assign (δ : TyEnv 0) (σ : Args) : TyEnv 0 :=
  fun i => @Ty.denote _ (plan isa).types δ (σ i)
private def prior := (Index.project isa).development.files.extension.comp (Index.finalExtension isa b)

private def convert : List UInt8 → List UInt8 :=
  readAt (plan isa) (prior isa b) (.external .toCharList) (assign isa (assign isa Fin.elim0 (args isa b)) Fin.elim0)

-- The first occurrence instantiates the imported polymorphic nth.
private def sub? (w : World) : Option (Fin 1 → Ty 0) := do
  let r ← (← refs? w ["String_extra", "nth"]).head?
  if e : r.scheme.arity = 1 then
    some (cast (congrArg (fun n => Fin n → Ty 0) e) r.args)
  else none

private def sub := (sub? (checked isa b).val.world).get (by cases isa <;> lem_rfl)
private def inst : TyEnv 1 := fun i => @Ty.denote _ (plan isa).types Fin.elim0 (sub isa b i)
private theorem inst_eq : inst isa b = byte := by
  funext i; cases Fin.eq_zero i; cases isa <;> lem_rfl

private def imported : List UInt8 → Nat → UInt8 :=
  cast (congrArg (fun δ : TyEnv 1 => List (δ 0).carrier → Nat → (δ 0).carrier)
    (inst_eq isa b)) (Index.nth isa b (inst isa b))

private theorem read_nth (s : List UInt8) (n : Nat) :
    nth isa b s n = imported isa b (convert isa b s) n := by
  cases isa <;> lem_rfl

private theorem convert_eq : convert isa b = id := readAt_eq _ _ _ _

private theorem transport (δ : TyEnv 1) (eq : δ = byte) :
    cast (congrArg (fun e : TyEnv 1 => List (e 0).carrier → Nat → (e 0).carrier) eq)
      (Index.nth isa b δ) = Index.nth isa b byte := by
  cases eq; rfl

public theorem specialized : nth isa b = Index.nth isa b byte := by
  funext s n
  rw [read_nth, convert_eq, imported, transport isa b _ (inst_eq isa b)]
  rfl

public theorem nth_eq (q : Compiled (Index.arms isa)) :
    nth isa (Index.body isa q) = Extra.nth (0 : UInt8) :=
  (specialized _ _).trans (Index.nth_value isa q byte)

public theorem realized (q : Compiled (Index.arms isa)) :
    (spec (Index.types isa)).Realized (checked isa (Index.body isa q)).val.world.frame := by
  let a := Index.body isa q
  refine realize (types_eq isa a) (spec (Index.types isa)) (symbol isa a).symbol ?_ (nth_eq isa q)
  have k : (symbol isa a).key = ["String_extra", "nth"] := by cases isa <;> lem_rfl
  exact (congrArg (checked isa a).val.world.lookup k.symm).trans (symbol isa a).found

end
end Silmaril.Logic.Lem.Library.Strings.Offset.Proofs
