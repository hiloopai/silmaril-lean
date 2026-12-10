module

public import Silmaril.Logic.Lem.Classes.Examples
public import Silmaril.Logic.Lem.Library.Basic.Operations
public import Silmaril.Logic.Lem.Library.Lists.Sites

/-! # The equality method selected by the list library -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Lists.Equality
open Core

/-- Read the first method of the same lowered dictionary used by the site
checker. Neither the type nor the selector implies structural equality. -/
def method {D : TypeModel} {n} (a : Ty n) (δ : TyEnv n) (d : Val δ (eqClass.dict a)) :
    Val δ a → Val δ a → Bool :=
  Classes.Dictionary.get δ d (⟨0, by decide⟩ : eqClass.Field)

variable {α β : Type} (eq : α → α → Bool)

def Structural := ∀ x y, eq x y = true ↔ x = y

def isPrefixOf : List α → List α → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => eq x y && isPrefixOf xs ys

def allDistinct : List α → Bool
  | [] => true
  | x :: xs => !(xs.any (eq x)) && allDistinct xs

def lookupBy (k : α) (xs : List (α × β)) :=
  (xs.find? (fun p => eq k p.1)).map Prod.snd

/-- The same equations occur in LemExtraDefs.delete_first. Absence
is observable even though deleteBy subsequently defaults to the input. -/
def deleteFirst (p : α → Bool) : List α → Option (List α)
  | [] => none
  | x :: xs => if p x then some xs else (deleteFirst p xs).map (x :: ·)

def deleteBy (e : α) (xs : List α) := (deleteFirst (eq e) xs).getD xs

def isPermutationBy : List α → List α → Bool
  | [], ys => ys.isEmpty
  | x :: xs, ys => match deleteFirst (eq x) ys with
    | none => false
    | some zs => isPermutationBy xs zs

end Silmaril.Logic.Lem.Library.Lists.Equality
