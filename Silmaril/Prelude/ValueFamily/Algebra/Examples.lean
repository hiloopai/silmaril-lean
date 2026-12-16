module

import Silmaril.Prelude.ValueFamily.Algebra.Category
import Silmaril.Prelude.ValueFamily.Algebra.Metadata

/-! A column can change representation without changing its tags. -/

namespace Silmaril.ValueFamily.Algebra.Examples
open CategoryTheory

abbrev Column (A : Type) : Descriptor A "column" := .mk

instance (A : Type) : FamilyClass (Descriptor A "column") := .const _ Unit (fun _ => A)
instance (A : Type) : Labels (Column A) := ⟨fun _ => some "id"⟩
instance (A : Type) : Ordered (Column A) :=
  ⟨1, fun _ => 0, fun _ => (), fun _ => rfl, fun i => by apply Fin.ext; omega⟩

abbrev Word := Column UInt32
abbrev Text := Column String
abbrev Row := Pair Word Text

-- The input order and label instances are per descriptor. The pair exports
-- uniform dictionaries to generic clients without requiring uniform inputs.
def labels {Fam : Type} [FamilyClass Fam] [OrderedFamilyClass Fam] [LabelsFamilyClass Fam]
    (f : Fam) := List.ofFn (fun i => label? f (fromFin f i))

example : labels Row = [some "id", some "id"] := rfl
example : labels Nil = [] := rfl

def row : Tuple Row := Pair.join ((fun _ => (42 : UInt32)), (fun _ => "rack-7"))

example : row (.inl ()) = (42 : UInt32) := rfl
example : (Pair.tupleEquiv Word Text row).2 () = "rack-7" := rfl
example : toFin Row (Sum.inr ()) = (1 : Fin 2) := rfl
example : fromFin Row (1 : Fin 2) = .inr () := rfl
example : ¬ UniqueLabels Row := by
  intro h
  have e : (Sum.inl () : Tag Row) = Sum.inr () :=
    UniqueAt.same (key := label? Row) (h (.inr ()) rfl) rfl
  cases e

-- Two fields can read the same source column. The map cannot preserve ordinals.
def display : Pull Row Word where
  run
    | .inl _ => ⟨(), id⟩
    | .inr _ => ⟨(), fun (n : UInt32) => toString n⟩

instance : Intersection UInt32 Word := ⟨fun _ n => n⟩
instance : Intersection (Tuple Row) Row := ⟨fun t f => f t⟩
instance : Product (Tuple Row) Row := ⟨id, fun _ _ => rfl, fun _ => rfl⟩

example : display.KeepsLabels := by rintro (s | t) <;> rfl
example : ¬ display.KeepsOrder := by intro h; have e : 1 = 2 := h.1; cases e
example : (display.lift (37 : UInt32) : Tuple Row) (.inl ()) = (37 : UInt32) := rfl
example : (display.view (T := UInt32)).project (.inr ()) 37 = toString (37 : UInt32) := rfl
example : True := by
  fail_if_success have : Product UInt32 Word := inferInstance
  trivial

-- A push map can deliberately merge arms. No discovery is assumed at the destination.
def render : Push Row Text where
  run
    | .inl _ => ⟨(), fun (n : UInt32) => toString n⟩
    | .inr _ => ⟨(), id⟩

instance : GetTag (Payload Row) Row := ⟨Sigma.fst⟩
instance : Variant (Payload Row) Row := ⟨Sigma.snd⟩
instance : Union String Text := ⟨fun _ s => s⟩

example : (render.lift (⟨.inr (), "37"⟩ : Payload Row) : String) = "37" := rfl
example : (render.view (T := String)).inject (.inl ()) (37 : UInt32) = toString (37 : UInt32) := rfl
example : True := by
  fail_if_success have : GetTag String Row := inferInstance
  trivial

def format : Push Word Text := Map.of (fun _ => ()) (fun _ (n : UInt32) => toString n)

-- Repeated tags across the two keys cause no ambiguity.
example : (format.pair format).KeepsOrder :=
  Map.KeepsOrder.pair (f := format) (h := format) ⟨rfl, fun _ => rfl⟩ ⟨rfl, fun _ => rfl⟩

def arrow : Obj.fields .push Word ⟶ Obj.fields .push Text :=
  format.asFields (fun _ => rfl) ⟨rfl, fun _ => rfl⟩

example : (Obj.forget .push True True).map arrow = format.asPlain := rfl
example : (Obj.payloadFunctor True True).map arrow ⟨(), (37 : UInt32)⟩ =
    ⟨(), toString (37 : UInt32)⟩ := rfl
example : ((Obj.tupleFunctor False False).map display.asPlain.op (fun _ => (9 : UInt32)))
    (.inl ()) = (9 : UInt32) := rfl
example (d : Direction) (l o : Prop) : MonoidalCategory (Obj d l o) := inferInstance
example (F : Type) [Family.{_,0,0} F] : Tuple (Pair F Nil) ≃ Tuple F × Tuple Nil :=
  Pair.tupleEquiv F Nil

abbrev Boxed := Column (UInt32 × Unit)

def wrap : Reindex Word Boxed where
  tags := Equiv.refl Unit
  values _ := ⟨fun n => (n, ()), Prod.fst, fun _ => rfl, fun _ => rfl⟩

example (n : UInt32) : push wrap.toPush ⟨(), n⟩ = ⟨(), (n, ())⟩ := rfl
example (n : UInt32) : pull wrap.toPull (fun _ => (n, ())) () = n := rfl
example : (wrap.trans wrap.symm).toPull = wrap.symm.toPull.comp wrap.toPull :=
  Reindex.toPull_trans _ _

-- One positional argument followed by arbitrarily many possible keywords.
-- Only the left component has a declaration order.
abbrev Keywords : Descriptor String "keywords" := .mk
instance : Family Keywords := ⟨String, fun _ => String⟩
instance : Labels Keywords := ⟨some⟩
local instance : Labels Word := Labels.absent Word

abbrev Args := Pair Word Keywords
local instance : Positions Keywords := Positions.absent _
local instance : Positional Keywords :=
  ⟨0, fun _ => none, Fin.elim0, fun _ => rfl, fun i => Fin.elim0 i, fun _ i _ => Fin.elim0 i⟩
local instance : Positions Args := Pair.positions _ _
local instance : Positional Args := Pair.positional _ _

example : ExactlyOne Args := by rintro (s | t) h <;> cases h
example : position? Args (Sum.inl ()) = some 0 := rfl
example : label? Args (Sum.inr "color") = some "color" := rfl
example : True := by
  fail_if_success have : Ordered Args := inferInstance
  trivial

-- All three declarations remain ordered. Only two have positions.
local instance : Positions Text := Positions.absent _
local instance : Positional Text :=
  ⟨0, fun _ => none, Fin.elim0, fun _ => rfl, fun i => Fin.elim0 i, fun _ i _ => Fin.elim0 i⟩

-- The opt-in constructors leave the default ordered positions alone.
example : position? Row (Sum.inr ()) = some 1 := rfl

local instance : Positions Row := Pair.positions _ _
local instance : Positional Row := Pair.positional _ _
abbrev More := Pair Row Word
local instance : Positions More := Pair.positions _ _
local instance : Positional More := Pair.positional _ _

example : Positional.count More = 2 := rfl
example : position? More (Sum.inl (Sum.inr ())) = none := rfl
example : position? More (Sum.inr ()) = some 1 := rfl
example : toFin More (Sum.inr ()) = (2 : Fin 3) := rfl
example : Positional.fromFin (F := More) (1 : Fin 2) = Sum.inr () := rfl

variable {A B : Type _} (F : A) (G : B) [Family.{_,0,0} F] [Family.{_,0,0} G]

example [FiniteTags F] [FiniteTags G] : FiniteTags (Pair F G) := inferInstance
example [Cardinality F] [Cardinality G] :
    Cardinality.count (Pair F G) = Cardinality.count F + Cardinality.count G := rfl
example [Cardinality F] [Cardinality G] : True := by
  fail_if_success have : Ordered (Pair F G) := inferInstance
  trivial

end Silmaril.ValueFamily.Algebra.Examples
