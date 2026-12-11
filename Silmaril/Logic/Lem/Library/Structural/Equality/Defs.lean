module

public import Silmaril.Logic.Lem.Library.Structural.Maybe.Thms
public import Silmaril.Logic.Lem.Library.Structural.Either.Thms
public import Silmaril.Logic.Lem.Library.Lists.Equality.Defs
import all Silmaril.Logic.Lem.Library.Structural.Source.Thms

/-! # Pinned Lem option and sum comparisons with explicit payload methods -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Structural
open Core Shallow Structural.Source
set_option maxRecDepth 40000

namespace Maybe.Source
variable {D : TypeModel} (h : (group old).Realizes D)

def equalFiles := lem_files% ["maybe.lem" => "type maybe 'a =\x20
  | Nothing
  | Just of 'a
val maybeEqualBy : forall 'a. ('a -> 'a -> bool) -> maybe 'a -> maybe 'a -> bool

let maybeEqualBy eq x y = match (x,y) with
  | (Nothing, Nothing) -> true
  | (Nothing, Just _) -> false
  | (Just _, Nothing) -> false
  | (Just x', Just y') -> (eq x' y')
end"]

def equalDev := equalFiles.link _ D ((check.plan h).withPatterns .hol).hooks (by lem_rfl)

def equalRef := (value? (equalDev h).development ["Maybe", "maybeEqualBy"]
  ⟨1, .arr (Basic.cmpTy (.param 0)) (Basic.cmpTy (nominal 0))⟩).get (by lem_rfl)

def optionBy {A} (eq : A → A → Bool) : Option A → Option A → Bool
  | none, none => true
  | some a, some b => eq a b
  | _, _ => false

end Maybe.Source

namespace Either.Source
variable {D : TypeModel} (h : (group old).Realizes D)

def equalFiles := lem_files% ["either.lem" => "type either 'a 'b
  = Left  of 'a
  | Right of 'b
val eitherEqualBy : forall 'a 'b. ('a -> 'a -> bool) -> ('b -> 'b -> bool) -> (either 'a 'b) -> (either 'a 'b) -> bool

let eitherEqualBy eql eqr (left: either 'a 'b) (right: either 'a 'b) =
  match (left, right) with
    | (Left l, Left l') -> eql l l'
    | (Right r, Right r') -> eqr r r'
    | _ -> false
  end"]

def equalDev := equalFiles.link _ D ((check.plan h).withPatterns .hol).hooks (by lem_rfl)

def equalRef := (value? (equalDev h).development ["Either", "eitherEqualBy"]
  ⟨2, .arr (Basic.cmpTy (.param 0)) (.arr (Basic.cmpTy (.param 1)) (Basic.cmpTy (nominal 0)))⟩).get (by lem_rfl)

def sumBy {A B} (f : A → A → Bool) (g : B → B → Bool) : A ⊕ B → A ⊕ B → Bool
  | .inl x, .inl y => f x y
  | .inr x, .inr y => g x y
  | _, _ => false

end Either.Source

end Silmaril.Logic.Lem.Library.Structural
