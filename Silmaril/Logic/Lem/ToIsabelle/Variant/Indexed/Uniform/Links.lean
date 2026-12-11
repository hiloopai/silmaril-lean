module

public import Silmaril.Logic.Lem.ToIsabelle.Variant.Ground.Example
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # The parameter-changing declaration and a regular Isabelle representation -/

@[expose] public section
namespace Silmaril.Logic.Lem.ToIsabelle.Variant.Indexed.Uniform
open Core Shallow Datatype.Indexed
open Variant.Ground.Example (files checked plan)
set_option maxRecDepth 30000

def original := lem_files% ["vine.lem" =>
"type vine ''w 'a = Leaf of 'a | Rise of ('a * knot (''w + 1) (bool * 'a))
and knot ''n 'b = Load of 'b | Back of list (vine 2 bool)
",
"graft.lem" =>
"open import Vine
val grow : forall 'a. 'a -> 'a -> vine 2 'a
let grow f x = Rise (f, Load (true, x))
val fetch : forall 'a. 'a -> vine 2 'a -> 'a
let fetch d t = match t with | Rise (_, (Load (_, x) : knot 3 (bool * 'a))) -> x | _ -> d end
"]

def regular := lem_files% ["vine.lem" =>
"type vine2 = Leaf of bool | Rise of (bool * knot3)
and knot3 = Load of (bool * bool) | Back of list (vine2)
",
"layers.lem" =>
"import Vine
type knot 'b = Load of 'b | Back of list Vine.vine2
type vine 'a = Leaf of 'a | Rise of ('a * knot (bool * 'a))
",
"graft.lem" =>
"open import Layers
val grow : forall 'a. 'a -> 'a -> vine 'a
let grow f x = Rise (f, Load (true, x))
val fetch : forall 'a. 'a -> vine 'a -> 'a
let fetch d t = match t with | Rise (_, (Load (_, x) : knot (bool * 'a))) -> x | _ -> d end
"]

/-- Graft changes only the import and two type spellings. -/
def client (modName v k : String) : String :=
  "open import " ++ modName ++
  "\nval grow : forall 'a. 'a -> 'a -> " ++ v ++ " 'a\nlet grow f x = Rise (f, Load (true, x))" ++
  "\nval fetch : forall 'a. 'a -> " ++ v ++ " 'a -> 'a\n" ++
  "let fetch d t = match t with | Rise (_, (Load (_, x) : " ++ k ++ " (bool * 'a))) -> x | _ -> d end\n"

theorem client_text :
    (files original).getLast? = some ("graft.lem", client "Vine" "vine 2" "knot 3") ∧
    (files regular).getLast? = some ("graft.lem", client "Layers" "vine" "knot") :=
  ⟨by lem_rfl, by lem_rfl⟩

theorem declarations : (files original).head? = (files Example.src).head? ∧
    ((files regular).head?).map Prod.snd = checked.render :=
  ⟨rfl, Variant.Ground.Example.generated.symm⟩

def before := original.standard .isabelle (by lem_rfl)
def after := regular.standard .isabelle (by lem_rfl)

theorem linked : Standard.linkSources .isabelle (files original) = .ok before ∧
    Standard.linkSources .isabelle (files regular) = .ok after :=
  ⟨original.standard_ok _, regular.standard_ok _⟩

attribute [local irreducible] before after Example.g checked

abbrev sw := before.development.world
abbrev tw := after.development.world
abbrev S := Example.g.schema

theorem source : Exported sw S :=
  ((exports? before S).get (by lem_rfl)).down

theorem cycle : Variant.Exported tw (Variant.Ground.schema checked) :=
  ((Variant.Ground.exports? checked after).get (by lem_rfl)).down

def outer := (after.prepared.groups.families[0]'(by decide +kernel)).schema
def inner := (after.prepared.groups.families[1]'(by decide +kernel)).schema

theorem outerExports : Variant.Exported tw outer :=
  Standard.Variant.exported after outer (by lem_rfl) (by decide +kernel) (by decide +kernel)

theorem innerExports : Variant.Exported tw inner :=
  Standard.Variant.exported after inner (by lem_rfl) (by decide +kernel) (by decide +kernel)

theorem agree : Datatype.Agrees S.header.old tw.types sw.types := by
  lem_show Datatype.Agrees S.header.old after.prepared.types before.prepared.types
  exact Variant.Ground.Example.agree (by decide +kernel) (by lem_rfl) (by lem_rfl)

abbrev site : plan.header.Index := ⟨0, by decide +kernel⟩
abbrev Reset := plan.Source sw.types site
abbrev Regular := @Val _ tw.types Fin.elim0 (plan.header.self Datatype.Adapter.anchor site)

noncomputable def reset : Reset ≃ Regular :=
  (Datatype.Indexed.Ground.member agree _ _ source.layout cycle.layout site).symm

abbrev A (δ : TyEnv 1) := (δ 0).carrier
def pair (δ : TyEnv 1) : TyEnv 1 := fun _ => prodCarrier ⟨Bool, false⟩ (δ 0)

end Silmaril.Logic.Lem.ToIsabelle.Variant.Indexed.Uniform
