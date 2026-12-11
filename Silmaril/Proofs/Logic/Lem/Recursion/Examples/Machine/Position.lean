module

public import Silmaril.Logic.Lem.Recursion.Examples.Machine.Meaning
import Silmaril.Proofs.Logic.Lem.Recursion.Examples.Machine.Equality
import Silmaril.Proofs.Logic.Lem.Recursion.Examples.Machine.Numbers
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Standard.Carriers

public section
namespace Silmaril.Logic.Lem.Recursion.Examples.Machine.Proofs
open Core Library.Structural
open scoped Shallow
set_option maxRecDepth 60000
noncomputable section
attribute [local irreducible] project value

section
variable {D : TypeModel} {old : List TypeCtor} {G : Datatype.Group (Maybe.header old)}
  (h : G.Realizes D) (e : G = Maybe.group old) (η : TyEnv 1)

private def inject : Option (η 0).carrier → Maybe.Value D η
  | none => cast (by cases e; rfl) (h.evalOp (ν := Fin.elim0) (c := Library.Structural.Source.tag e 0 (0 : Fin 2)) η .ctor)
  | some x =>
    let f : (η 0).carrier → Maybe.Value D η :=
      cast (by cases e; rfl) (h.evalOp (ν := Fin.elim0) (c := Library.Structural.Source.tag e 0 (1 : Fin 2)) η .ctor)
    f x

private theorem inject_eq (x : Option (η 0).carrier) :
    inject h e η x = Maybe.pack (e ▸ h) η x := by
  cases e; cases x with
  | none => exact h.ctor_eq Fin.elim0 0 (0 : Fin 2) η (fun i => i.elim0)
  | some y => exact h.ctor_eq Fin.elim0 0 (1 : Fin 2) η (fun _ => y)
end

variable (isa : Bool) (δ : TyEnv 1)
private abbrev A := (δ 0).carrier
private abbrev Ret := @Val _ (types isa) δ (Maybe.ty .nat)
private abbrev Dict := @Val _ (types isa) δ (Library.Lists.eqClass.dict elt)

private def put (x : Option Nat) : Ret isa δ :=
  inject (original isa) (profile isa) (fun _ => @Ty.denote _ (types isa) δ .nat) x

private theorem put_eq (x : Option Nat) : put isa δ x = reprOption isa δ .nat x :=
  inject_eq (original isa) (profile isa) (fun _ => @Ty.denote _ (types isa) δ .nat) x

private def table (xs : List (A δ)) :
    List (A δ) × (Dict isa δ → List (A δ) → A δ → Nat → Ret isa δ) :=
  xs.foldr (fun y p => (y :: p.1, fun dm _ x i =>
    if equal x y then put isa δ (some i) else p.2 dm p.1 x (arith isa δ false i (number isa δ false 1)))) ([], fun _ _ _ _ => put isa δ none)

private theorem code (dm : Dict isa δ) (xs : List (A δ)) :
    (value isa .pos).apply δ dm xs = (table isa δ xs).2 dm xs := by cases isa <;> lem_rfl

private theorem next {α : Type} (x y : α) (xs : List α) (i : Nat) :
    locate (y :: xs) x i = if equal x y then some i else locate xs x (i+1) := by
  classical
  by_cases h : x = y
  · subst y; simp [locate, List.idxOf?_cons, equal_iff]
  · simp [locate, List.idxOf?_cons, equal_iff, h, Ne.symm h, Function.comp_def, Nat.add_left_comm, Nat.add_comm]

private theorem table_eq (dm : Dict isa δ) (xs l : List (A δ)) (x : A δ) (i : Nat) :
    (table isa δ xs).2 dm l x i = put isa δ (locate xs x i) := by
  induction xs generalizing l i with
  | nil => rfl
  | cons y xs ih =>
    let p := table isa δ xs
    change (if equal x y then put isa δ (some i) else p.2 dm p.1 x (arith isa δ false i (number isa δ false 1))) = _
    rw [next, ih, arith_eq, number_eq]
    split <;> rfl

theorem pos_eq : (value isa .pos).apply δ = expected isa .pos δ := by
  funext dm xs x i
  erw [code, table_eq, put_eq]
  rfl

end
end Silmaril.Logic.Lem.Recursion.Examples.Machine.Proofs
