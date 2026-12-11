module

import all Silmaril.Logic.Lem.Shallow.Standard
meta import Silmaril.Logic.Lem.Standard.Defs

/-! # Inferred ordinary and qualified schemes from parsed files -/

namespace Silmaril.Logic.Lem.Elaboration
open scoped Shallow

private def base := ("base.lem", "val id [`same`] : forall 'a. 'a -> 'a let inline id x = x")
private def run (t : Surface.Target) (body : String) : Check (Option Nat × List Bool) :=
  (Standard.linkSources t [("client.lem", "open import Base " ++ body), base]).map fun d =>
    ((d.development.world.lookup ["Client","f"]).map (·.1.arity), d.development.claims.map Claim.run)

private def client := "let f x = let g y = same y in g x
  assert first : f true
  assert second : (f (fun x -> x)) false
  assert third : let g y = same y in g true"

#guard [Surface.Target.hol, .isabelle].all fun t =>
  (run t client).toOption == some (some 1, [true,false,true]) &&
  (run t "let f = Base.id").toOption == some (some 1, []) &&
  (run t "let f same x = same x").toOption == some (some 2, []) &&
  !(run t "let bad = let g x = same x in (g true, g [true])").isOk &&
  !(run t "let bad x = same (x x)").isOk &&
  !(run t "let bad x = same missing").isOk &&
  !(run t "let bad = let hidden x = same x in true").isOk

private def files := lem_files% ["first.lem" => "
  class (Check 'a) val test : 'a -> 'a -> bool end
  let probe x y = test x y
  val keep : forall 'a. 'a -> 'a
  let inline keep x = x",
  "next.lem" => "import First let run x = First.keep x"]

private def linked := lem_standard% files .hol
private def ordinary := lem_export% linked.development ["Next","run"]
  ⟨1, .arr (.param 0) (.param 0)⟩
private def overloaded := lem_export% linked.development ["First","probe"]
  ⟨1, .arr (.prod (.arr (.param 0) (.arr (.param 0) .bool)) .bool) (.arr (.param 0) (.arr (.param 0) .bool))⟩

private def keep (A : HOL.Pointed) : A.carrier → A.carrier := lem_at% ordinary [A]
private def check (A : HOL.Pointed) :
    ((A.carrier → A.carrier → Bool) × Bool) → A.carrier → A.carrier → Bool := lem_at% overloaded [A]

example (A : HOL.Pointed) (x : A.carrier) : keep A x = x := by lem_rfl

example (A : HOL.Pointed) (cmp : A.carrier → A.carrier → Bool) (b : Bool) (x y : A.carrier) :
    check A (cmp,b) x y = cmp x y := by lem_rfl

end Silmaril.Logic.Lem.Elaboration
