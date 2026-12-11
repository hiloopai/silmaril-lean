module

public import Silmaril.Logic.Lem.ToIsabelle.Witness
public import Silmaril.Logic.Lem.Surface.Defs

@[expose] public section

/-! # A parsed recursive relation with a bound variable -/

namespace Silmaril.Logic.Lem.ToIsabelle.ParsedRelation

open Core Indreln Indreln.Source
open Elaboration (World Scope)

def source := "indreln [flip : bool -> bool -> bool]
  seed : forall. true ==> flip false true
  and step : forall x. flip false x ==> flip x false"

def scope : Scope := {path := ["Pairs"], visible := .mk [] [] []}

abbrev Rules (d : Surface.Decl) := Export {} World.initial scope .isabelle d

attribute [local instance] TypeModel.unit

variable {d : Surface.Decl} (a : Rules d) (i : Fin a.members.length)
    (h : ∀ j, (a.linked.sig i).types j = .bool)

def assignment : TyEnv a.linked.ps.length := fun _ => ⟨Unit, ()⟩

def query (x y : Bool) : Atom World.initial.frag a.linked.sig (Fin.elim0 : Ctx a.linked.ps.length 0) :=
  ⟨i, fun j => (h j).symm ▸ .bool (if j.val = 0 then x else y)⟩

/-- Interpret the inlined body using only the initial primitives, data
operations and full universal quantification. -/
def valid (x y : Bool) : Prop :=
  let t := Compile.query a.linked.block (query a i h x y)
  Isabelle.Pure.Valid (Isabelle.HOL.expand ((frame t).model (Compile.model World.initial.model)
    (assignment a))) (fits t).sentence

def Verified : Prop :=
  ∃ f d, Surface.parseFileNamed "pairs.lem" source = .ok f ∧ f.decls = [d] ∧
    ∃ (a : Rules d) (i : Fin a.members.length) (h : ∀ j, (a.linked.sig i).types j = .bool),
      linkDecl {} World.initial scope .isabelle d = .ok a ∧ a.linked.ps = [] ∧
      a.linked.key i = ["Pairs", "flip"] ∧ (a.linked.sig i).arity = 2 ∧
      valid a i h true false ∧ ¬ valid a i h true true

end Silmaril.Logic.Lem.ToIsabelle.ParsedRelation
