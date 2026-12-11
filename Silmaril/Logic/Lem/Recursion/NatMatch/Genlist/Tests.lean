module

import Silmaril.Logic.Lem.Recursion.NatMatch.Genlist.Defs
meta import Silmaril.Logic.Lem.Recursion.NatMatch.Genlist.Defs

/-! # Original and modified list generators under both selections -/

namespace Silmaril.Logic.Lem.Recursion.NatMatch.Genlist.Tests

private def src := (sources.headD ("", "")).2

private def run (isa : Bool) (text : String) : Option (List Nat) := do
  let .ok d := Lem.Standard.linkSources (target isa) [("list.lem", text)] | none
  let g ← Shallow.value? d.development ["List", "genlist"] ⟨1, Kind.generate.type⟩
  let f : (Nat → Nat) → Nat → List Nat := g.apply (fun _ => ⟨Nat, 0⟩)
  return f (fun i => i * i) 4

-- Change both the ordinary and the inline combining operation. The
-- same termination argument now yields the opposite list order.
#guard [false, true].all fun isa =>
  run isa src == some [0,1,4,9] && run isa (src.replace "l ++ [e]" "e :: l") == some [9,4,1,0]

private def rejects (fromText toText reason : String) : Bool :=
  let files := [("list.lem", src.replace fromText toText)]
  (Elaboration.parseSources files).isOk && [false, true].all fun isa =>
    match Lem.Standard.linkSources (target isa) files with
    | .ok _ => false
    | .error e => e.message.contains reason

#guard rejects "genlist f n')" "genlist f n)" "cannot certify"
#guard rejects "(f n')" "(f n)" "cannot certify"
#guard rejects "(genlist f n')" "(genlist (fun i -> f n) n')" "cannot certify"
#guard rejects "(0:nat) -> []" "(0:nat) -> genlist f n" "cannot certify"
#guard rejects "n' + 1" "n' + 2" "disjoint"
#guard rejects "n' + 1" "n + 1" "disjoint"
#guard rejects "match (n : nat)" "match (n : bool)" "disjoint"
#guard rejects "(0:nat)" "(0:bool)" "scrutinee"

end Silmaril.Logic.Lem.Recursion.NatMatch.Genlist.Tests
