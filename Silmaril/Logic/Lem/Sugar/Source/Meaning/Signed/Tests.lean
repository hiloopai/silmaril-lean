module

import Silmaril.Logic.Lem.Sugar.Source.Meaning.Signed.Thms
import all Silmaril.Logic.Lem.Sugar.Source.Meaning.Read
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Sugar.Source.Meaning.Signed.Focus
import all Silmaril.Logic.Lem.Surface.Parser.Certificate.Equality
meta import Silmaril.Logic.Lem.Sugar.Source.Meaning.Signed.Thms
meta import Lean.Util.CollectAxioms

/-! # Reading imported, arity-sensitive calls under original binders -/

namespace Silmaril.Logic.Lem.Sugar.Source.Meaning.Signed.Tests
open Core Elaboration Reconstruction.Expression
open scoped Shallow
set_option maxRecDepth 60000
set_option Elab.async false

private def input := lem_files% [
  "base.lem" => "type triple = bool * bool * bool
type nested = bool * (bool * bool)
class (Tag 'a) val test : 'a -> set 'a -> bool end
instance forall 'a 'b. (Tag ('a * 'b)) let test x s = false end
instance forall 'a 'b 'c. (Tag ('a * 'b * 'c)) let test x s = true end
val gate : bool -> bool -> bool
let inline gate p q = if p then q else false",
  "client.lem" => "open import Base
val flat : set triple -> bool
let flat s = exists (b MEM [true]). test (b,true,false) s
val nest : set nested -> bool
let nest s = exists (b MEM [true]). test (b,(true,false)) s
val holds : (triple -> bool) -> bool
let holds p = let zs = {(true,true,true)} in
    if forall (z IN zs). gate (p z) true then true else false
val flipped : (triple -> bool) -> bool
let flipped p = let zs = {(true,true,true)} in
    if forall (z IN zs). gate (p z) true then false else true
val shadow : set triple -> set nested -> bool
let shadow s t = exists (s MEM [t]). test (true,(true,false)) s
val outer : set triple -> set nested -> bool
let outer s t = exists (u MEM [t]). test (true,true,false) s
val inner : set triple -> set triple -> bool
let inner s t = exists (s MEM [t]). test (true,true,false) s
val image : set triple -> set (bool * bool)
let image s = {(x,y) | forall (x MEM [true]) (y MEM [false]) |
    exists (z MEM [true]). test (x,y,z) s}"]

private def linked (isa : Bool) := input.standard (if isa then .isabelle else .hol) (by cases isa <;> lem_rfl)
private abbrev dev (isa : Bool) := (linked isa).development
private abbrev prep (isa : Bool) := (linked isa).prepared
private abbrev world (isa : Bool) := (dev isa).world
private abbrev jobs (isa : Bool) := (dev isa).files.jobs

private abbrev triple : Ty 0 := .prod .bool (.prod .bool .bool)
private abbrev probe : Signature := ⟨[], .arr (Sets.ty triple) .bool⟩
private abbrev image : Signature := ⟨[], .arr (Sets.ty triple) (Sets.ty (.prod .bool .bool))⟩
private abbrev holds : Signature := ⟨[], .arr (.arr triple .bool) .bool⟩

private def read (isa : Bool) (js : List Job) (file : String) (ns : Namespace) (ps : List String) :=
  let p := prep isa
  let b := dev isa
  let R := reader p (.refl _) js file (L := Reconstruction.Whole.Alignment.ordinary.install)
    (fun _ _ _ => none) p.hooks (fun _ => none) none 32
  R.expression b.world b.files.extension.rules_eq b.files.extension.types_eq ns ps

private def find (isa : Bool) (name : String) (sig : Signature) (js := jobs isa) (file := "client.lem") :=
  Read.definitionWith? (dev isa) ["Client", name] sig
    (fun ns => emit (prep isa) (.refl _) js file (world isa) ns sig.params)
    (fun ns => meets (prep isa) (.refl _) js file (world isa) ns sig.params)
    (fun _ ns => read isa js file ns sig.params)

private abbrev pairSig : Signature := ⟨[], .arr (Sets.ty triple) probe.result⟩

-- Each intact definition needs the new proposal. A different file,
-- an absent signed job, or an ambiguous match cannot supply its key.
private def accepted (isa : Bool) :=
  [("flat", probe), ("nest", probe), ("holds", holds), ("flipped", holds),
   ("shadow", pairSig), ("outer", pairSig), ("inner", pairSig), ("image", image)].all fun (name, sig) =>
    (find isa name sig).isSome && (find isa name sig []).isNone &&
      (find isa name sig (jobs isa) "base.lem").isNone &&
      (find isa name sig (jobs isa ++ jobs isa)).isNone

#guard accepted false && accepted true

-- Keep both original headers. Attempt to issue the wrong dictionary,
-- the other branch, or the shadowed name's old slot at the same Core type.
private def exchange (isa : Bool) (sig : Signature) (l r : String) : Bool := Id.run do
  let some u := find isa l sig | return false
  let some v := find isa r sig | return false
  let run := read isa (jobs isa) "client.lem"
  return (run u.ns sig.params [] Fin.elim0 u.rhs.val (v.value.saved v.available)).isNone &&
    (run v.ns sig.params [] Fin.elim0 v.rhs.val (u.value.saved u.available)).isNone

#guard [false, true].all fun b => exchange b probe "flat" "nest" &&
  exchange b holds "holds" "flipped" && exchange b pairSig "shadow" "inner" &&
  exchange b pairSig "inner" "outer"

private def found (isa flat : Bool) :=
  (find isa (if flat then "flat" else "nest") probe).get (by cases isa <;> cases flat <;> lem_rfl)

-- The two tests distinguish instance selection for every possible set.
private theorem answers (isa flat : Bool) (s : @Val _ (prep isa).types Fin.elim0 (Sets.ty triple)) :
    denote (found isa flat) Fin.elim0 s = flat := by
  rw [← denotes]
  cases isa <;> cases flat <;> lem_rfl

run_cmd do
  for n in [``Focus.keys_heq, ``licensed, ``realizes, ``denotes, ``reader, ``found, ``answers] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext, ``Quot.sound, ``Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {n}"

end Silmaril.Logic.Lem.Sugar.Source.Meaning.Signed.Tests
