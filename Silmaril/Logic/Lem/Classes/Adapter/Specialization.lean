module

import Silmaril.Logic.Lem.Standard.Defs
meta import Silmaril.Logic.Lem.Standard.Defs

/-! # Dictionary selection at source and numeric specialization boundaries -/

namespace Silmaril.Logic.Lem.Classes.Adapter.Specialization

private def src := "
class (Tag 'a) val tag : 'a -> bool end
instance forall 'a 'b. (Tag ('a * 'b)) let tag x = false end
instance forall 'a 'b 'c. (Tag ('a * 'b * 'c)) let tag x = true end
val front [`first`] : forall 'a ''n. Tag 'a; ''n >= 1 => vector 'a ''n -> bool
let front xs = tag xs.[0]
val phantom : forall 'a ''w. Tag 'a; ''w >= 2 => 'a -> bool
let phantom x = tag x
"

private def rejected {α} (r : Elaboration.Check α) : Bool :=
  match r with
  | .error e => e.message.contains "tuple grouping"
  | .ok _ => false

private def check (t : Surface.Target) : Bool :=
  let link := fun s => Standard.linkSources t [("shape.lem", src ++ s)]
  match link "assert ok : first [|(true,true)|]" with
  | .error _ => false
  | .ok d =>
    let path : Surface.Path := ⟨⟨default, "Shape"⟩, [⟨default, "phantom"⟩]⟩
    let pair : Core.Ty 0 := .prod .bool .bool
    let wide := Core.Ty.prod .bool pair
    d.development.claims.map Elaboration.Claim.run == [false] &&
      (d.specializeQualified path [2] [pair] (.arr pair .bool)).isOk &&
      rejected (d.specializeQualified path [2] [wide] (.arr wide .bool)) &&
      rejected (link "assert p : first [|(true,(true,true))|]") &&
      rejected (link "assert p : front [|(true,true,true)|]") &&
      rejected (link "val fixed : forall ''n. ''n >= 1 => vector (bool * (bool * bool)) ''n -> bool
        let fixed xs = tag xs.[0]") &&
      rejected (link "let id x = x assert p : tag (id (true,(true,true)))") &&
      rejected (link "val use : (bool * (bool * bool)) -> bool let use x = tag x") &&
      rejected (link "assert p : tag ((true,true,true) : bool * (bool * bool))")

#guard [Surface.Target.hol, .isabelle].all check

end Silmaril.Logic.Lem.Classes.Adapter.Specialization
