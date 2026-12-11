module

public import Silmaril.Logic.Lem.Library.Structural.Maybe.Thms
import all Silmaril.Logic.Lem.Library.Structural.Source.Thms

/-! # Parsed Maybe.map and Maybe.bind -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Structural.Maybe.Source
open Core Shallow Structural.Source

set_option maxRecDepth 40000

def monadFiles := lem_files% ["maybe.lem" => "type maybe 'a =\x20
  | Nothing
  | Just of 'a
val maybe : forall 'a 'b. 'b -> ('a -> 'b) -> maybe 'a -> 'b
let maybe d f mb = match mb with\x20
  | Just a -> f a
  | Nothing -> d
end
val map : forall 'a 'b. ('a -> 'b) -> maybe 'a -> maybe 'b\x20
let map f = maybe Nothing (fun v -> Just (f v))
val bind : forall 'a 'b. maybe 'a -> ('a -> maybe 'b) -> maybe 'b\x20
let bind mb f = maybe Nothing f mb"]

variable {D : TypeModel} (h : (group old).Realizes D)

def resultArg (i : Fin 1) : Ty 2 :=
  (Datatype.Template.arguments ([.param 1] : List (Numeric.Ty 2 0)) i).erase Fin.elim0
def resultTy : Ty 2 := .named Maybe.head sizes resultArg

def resultParams (D : TypeModel) (δ : TyEnv 2) : TyEnv 1 := fun i => @Ty.denote _ D δ (resultArg i)
def resultRep (δ : TyEnv 2) : Option (δ 1).carrier ≃ @Val _ D δ resultTy := reprAt h sizes (resultParams D δ)

variable (t : Surface.Target) (ht : t = .hol ∨ t = .isabelle)

def monadDev := monadFiles.link _ D ((check.plan h).withPatterns t).hooks (by rcases ht with rfl | rfl <;> lem_rfl)

def mapRef := (value? (monadDev h t ht).development ["Maybe", "map"]
  ⟨2, .arr (.arr (.param 0) (.param 1)) (.arr (nominal 1) resultTy)⟩).get (by rcases ht with rfl | rfl <;> lem_rfl)

def bindRef := (value? (monadDev h t ht).development ["Maybe", "bind"]
  ⟨2, .arr (nominal 1) (.arr (.arr (.param 0) resultTy) resultTy)⟩).get (by rcases ht with rfl | rfl <;> lem_rfl)

end Silmaril.Logic.Lem.Library.Structural.Maybe.Source
