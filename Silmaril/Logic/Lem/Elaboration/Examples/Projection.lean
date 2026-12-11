module

public import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.Thms
public import Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Shallow.Standard
meta import Silmaril.Logic.Lem.Standard.Defs

/-! # Original unsigned tuple projection at three independent carriers -/

@[expose] public section
namespace Silmaril.Logic.Lem.Elaboration.Examples.Projection
open scoped Shallow
open Reconstruction.Expression.Read
set_option maxRecDepth 32000

def input := lem_files% ["projection.lem" => "let middle ((x,y,z) : _ * _ * _) = y"]

def project (isa : Bool) := input.standard (if isa then .isabelle else .hol) (by cases isa <;> lem_rfl)
abbrev sig : Signature := ⟨["#0", "#1", "#2"],
  .arr (.prod (.param 0) (.prod (.param 1) (.param 2))) (.param 1)⟩

def middle (isa : Bool) :=
  (Combined.public? (project isa) ["Projection", "middle"] sig 16).get (by cases isa <;> lem_rfl)

theorem key (isa : Bool) :
    let d := (project isa).development
    (Shape.sourceScheme d.world (middle isa).ns ["Projection", "middle"] sig.scheme).map Subtype.val =
      some (.arr (TupleShape.tuple [.param 0, .param 1, .param 2]) (.param 1)) := by
  cases isa <;> apply of_decide_eq_true <;> lem_rfl

variable (δ : Core.TyEnv 3) (x : (δ 0).carrier) (y : (δ 1).carrier) (z : (δ 2).carrier)

theorem value (isa : Bool) : Combined.denote (middle isa) δ (x,y,z) = y := by
  rw [← Combined.denotes]
  cases isa <;> lem_rfl

attribute [local irreducible] project middle

theorem hol4 (V : HOL4.FromLem.Family.Vocabulary 3) (stem : String) :
    (middle false).value.readHOL4 (middle false).available V stem δ (x,y,z) = y := by
  exact (congrFun (Combined.hol4 (middle false) V stem δ) (x,y,z)).trans (value δ x y z false)

theorem isabelle :
    (middle true).value.readIsabelle (middle true).available δ (x,y,z) = y := by
  exact (congrFun (Combined.isabelle (middle true) δ) (x,y,z)).trans (value δ x y z true)

private def library := "
let pick ((_,y,_) : _ * _ * _) = y
let select ((x,(y,z)) : _ * (_ * _)) = z
let shuffle ((x,_,z) : 'a * _ * 'a) w = ((z,w,x) : _ * _ * _)
let apply f ((_,y,_) : _ * _ * _) = f y"

private def client := "open import Lib
assert a : pick ([true],true,false)
assert b : select (true,(false,false))
assert c : pick (shuffle ([false],false,[true]) true)
assert d : apply (fun x -> x) (false,true,false)"

#guard [Surface.Target.hol, .isabelle].all fun t =>
  let result := Standard.linkSources t [("lib.lem", library), ("use.lem", client)]
  result.toOption.map (fun d => d.development.claims.map Claim.run) == some [true, false, true, true]

private def invalid := [
  "let f ((x,(y,z)) : _ * _ * _) = y",
  "let f ((x,y,z) : _ * (_ * _)) = y",
  "let f ((x,y,x) : _ * _ * _) = y",
  "let f x ((x,y,z) : _ * _ * _) = y",
  "let f ((x,y,z) : 'a * _ * 'b) = (z : 'a)",
  "let f ((x,y,z) : _ * _ * _) = ((x,(y,z)) : _ * _ * _)",
  "let f ((x,y,z) : _ * _ * _) = missing",
  "let f = pick (true,(true,false))",
  "let f = select (true,false,true)"]

#guard [Surface.Target.hol, .isabelle].all fun t => invalid.all fun src =>
  (Surface.parseFileNamed "use.lem" src).isOk &&
    !(Standard.linkSources t [("lib.lem", library), ("use.lem", "open import Lib " ++ src)]).isOk

end Silmaril.Logic.Lem.Elaboration.Examples.Projection
