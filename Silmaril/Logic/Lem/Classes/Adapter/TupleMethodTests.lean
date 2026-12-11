module

import Silmaril.Logic.Lem.Standard.Defs
meta import Silmaril.Logic.Lem.Standard.Defs

/-! # The implicit scheme, lexical frame and dictionary order of a repacked tuple -/

namespace Silmaril.Logic.Lem.Classes.Adapter.TupleMethodTests
open Elaboration

private def lib := "
class (Rel 'a) val test : 'a -> 'a -> bool end
instance (Rel bool) let test x y = x end
instance forall 'a. (Rel (list 'a)) let test x y = false end
instance forall 'a 'b. Rel 'b, Rel 'a => (Rel ('a * 'b))
  let test = fun (x,y) (u,v) -> test x u
end"

private def uses := "open import P
let rel (a,b,c) (d,e,f) = test (a,(b,c)) (d,(e,f))
let rev (a,b,c) (d,e,f) = P.test (d,(e,f)) (a,(b,c))
let perm (a,b,c) (d,e,f) = test (b,(a,c)) (e,(d,f))
assert fallback : perm (false,true,false) (true,false,true)
assert normal : rel (true,[false],true) (false,[true],false)
assert reverse : rev (true,[false],true) (false,[true],false)"

private def decline := [
  "let rel (a,b,c) (d,e,f) = test (a,b,c) (d,e,f)",
  "let rel (a,b,c) (d,e,f) = test ((a,b),c) ((d,e),f)",
  "let rel (a,b,c) (d,e,f) = test (b,(a,c)) (d,(e,f))",
  "let rel (a,b,c) (d,e,f) = test (a,(b,c)) (a,(b,c))",
  "let rel (test,b,c) (d,e,f) = test (test,(b,c)) (d,(e,f))"]

private def check (t : Surface.Target) : Check (List Bool × List Bool) :=
  (Standard.linkSources t [("p.lem", lib), ("m.lem", uses)]).map fun d =>
    let b := d.development
    let notes := d.prepared.classes.readNotes (w := b.world) b.files.extension.rules_eq
    let hints := b.files.jobs.filterMap fun job => do
      let .install s decl _ := job | none
      let (name, rhs) ← binding decl.val
      let ctx := (inventory notes s.visible).context
      let hint := tupleMethod? b.world ctx s.visible 512
      let q ← hint rhs
      let noHint := fun text => ((Surface.parseFileNamed "m.lem" text).toOption.bind fun f =>
        f.decls.head?.bind fun site => binding site.val).any fun x => (hint x.2).isNone
      return q.plain.arity == 3 && q.needs.map (·.param.val) == [2,1,0] &&
        propose b.world ctx s.visible 512 rhs == some q &&
        ctx.qualified.lookup (s.key (primary s name)) == some q &&
        (tupleMethod? b.world { ctx with factories := [] } s.visible 512 rhs).isNone &&
        decline.all noHint
    (b.claims.map Claim.run, hints)

#guard (check .hol).toOption == some ([true, true, false], [true, true])
#guard (check .isabelle).toOption == some ([true, true, false], [true, true])

end Silmaril.Logic.Lem.Classes.Adapter.TupleMethodTests
