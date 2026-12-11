module

import all Silmaril.Logic.Lem.Shallow.Standard
import Silmaril.Logic.Lem.Numeric.Class.Standard
meta import Silmaril.Logic.Lem.Numeric.Class.Standard
import Silmaril.Logic.Lem.Numeric.Class.Read
meta import Lean.Util.CollectAxioms

/-! # Located numeric class sources under both prover selections -/

namespace Silmaril.Logic.Lem.Numeric.Class.Tests
open scoped Shallow

private def files := lem_files% ["test.lem" => "class (C ''n) val run : vector bool ''n -> bool end
instance (C 2) let run v = v.[1] end
let test = (run : vector bool 2 -> bool)"]

variable {t : Surface.Target} (ht : t = .hol ∨ t = .isabelle)

private def p := (Shallow.success (Standard.prepare t files.val)
    (by rcases ht with rfl | rfl <;> lem_rfl)).val

private def linked := files.link _ _ (standard (p ht)).hooks (by rcases ht with rfl | rfl <;> lem_rfl)

private theorem jobs : (linked ht).development.files.jobs.length = 3 := by rcases ht with rfl | rfl <;> lem_rfl
private abbrev sc : Elaboration.Signature := ⟨[], .arr (Vector.vec .bool 2) .bool⟩

private def checked := (Meaning.definition? (part (p ht)) (linked ht).development ["Test", "test"] sc 32).get
  (by rcases ht with rfl | rfl <;> lem_rfl)

private theorem standard_meaning : (checked ht).value.apply Fin.elim0 = Meaning.denote (checked ht) Fin.elim0 :=
  Meaning.denotes (checked ht) _

-- The same files with explicit vector carriers permit kernel evaluation.
private abbrev D := Vector.types .unit
private def use (t : Surface.Target) := ((adapter t D).combine (Numeric.Adapter.adapter t .unit) rfl).hooks
private def small := files.link _ D (use t) (by rcases ht with rfl | rfl <;> lem_rfl)
private def cert := (Meaning.definition? (Elaboration.Component.left (a := rules t)
  (b := Numeric.Adapter.rules t .unit) rfl) (small ht).development ["Test", "test"] sc 32).get
    (by rcases ht with rfl | rfl <;> lem_rfl)

private theorem second (xs : Fin 2 → Bool) : (cert ht).value.apply Fin.elim0 xs = xs 1 := by
  rcases ht with rfl | rfl <;> lem_rfl

private theorem interpreted (xs : Fin 2 → Bool) : Meaning.denote (cert ht) Fin.elim0 xs = xs 1 :=
  (congrFun (Meaning.denotes (cert ht) _).symm xs).trans (second ht xs)

example (V : HOL4.FromLem.Family.Vocabulary 0) (stem : String) (xs : Fin 2 → Bool) :
    (cert (.inl rfl)).value.readHOL4 (cert (.inl rfl)).available V stem Fin.elim0 xs = xs 1 :=
  (congrFun ((cert (.inl rfl)).value.readHOL4_eq ..) xs).trans (second (.inl rfl) xs)

example (xs : Fin 2 → Bool) :
    (cert (.inr rfl)).value.readIsabelle (cert (.inr rfl)).available Fin.elim0 xs = xs 1 :=
  (congrFun ((cert (.inr rfl)).value.readIsabelle_eq ..) xs).trans (second (.inr rfl) xs)

private def check (t : Surface.Target) (ss : Elaboration.Sources) : Except String (List Bool) :=
  match Elaboration.parseSources ss with
  | .error _ => .error "parse"
  | .ok fs =>
    match Standard.prepare t fs with
    | .error e => .error e.message
    | .ok p =>
      match Elaboration.linkFilesWith _ _ (standard p).hooks fs with
      | .error e => .error e.message
      | .ok b => .ok (b.claims.map Elaboration.Claim.run)

private def modules : Elaboration.Sources := [
  ("pred.lem", "class (D ''w)
val start [`first`] : vector bool ''w -> bool
val make : bool -> vector bool ''w
end"),
  ("two.lem", "open import Pred
instance (D 2)
let make b = [| b; false |]
let start xs = xs.[0]
end"),
  ("three.lem", "open import Pred
instance (D 3)
let start xs = xs.[1]
let make b = [| false; b; true |]
end"),
  ("use.lem", "open import Pred Two Three
module P = Pred
let v = (P.make true : vector bool 3)
assert yes : first v
assert no : P.start [|false;true|]")]

-- The header and signed client from ident_backend/classes.lem.
-- Its binary literal is an overloaded numeral in the pinned lexer.
private def resultWidth (bits : String) :=
  "class (V ''n) val parse_vec : string -> vector bit ''n end " ++
  "instance (V 4) let parse_vec s = " ++ bits ++ " end " ++
  "val g : string -> vector bit 4 let g x = parse_vec x"

private def cls := "class (C ''n) val run : vector bool ''n -> bool end"
private def inst := "instance (C 2) let run v = v.[1] end"

-- An override has the same width and erased type. The old client
-- retains the factory from its original lexical world.
private def override : Elaboration.Sources := [
  ("old.lem", cls ++ "\n" ++ inst ++ "\nlet earlier = (run : vector bool 2 -> bool)"),
  ("later.lem", "open import Old
instance (C 2) let run v = v.[0] end
assert now : run [|true;false|]
assert was : earlier [|true;false|]")]

private def positive (t : Surface.Target) : Bool :=
  let one := fun s => (check t [("c.lem", cls ++ "\n" ++ s)]).toOption
  (check t modules).toOption == some [true, false] &&
    (check t override).toOption == some [true, false] &&
    (check t [("bits.lem", resultWidth "[| #0; #0; #0; #0 |]")]).isOk &&
    one "instance (C 0) let run v = true end assert empty : run ([| |] : vector bool 0)" == some [true] &&
    one (inst ++ " let shadow run = run true assert local : shadow (fun x -> x)") == some [true]

private def rejected (t : Surface.Target) (s : String) : Bool :=
  match check t [("c.lem", s)] with | .ok _ => false | .error msg => msg != "parse"

private def negative (t : Surface.Target) : Bool :=
  rejected t (resultWidth "0b0000") &&
    rejected t "class (C ''n) val f : vector bool ''m end" &&
    rejected t "class (C ''n) val f : vector 'a ''n end" &&
    ["instance (C bool) let run v = true end",
     "instance forall ''w. (C ''w) let run v = true end",
     "default_instance forall ''w. (C ''w) let run v = true end",
     "instance (C 1) let run v = v.[1] end",
     "instance (C 1) let run v = v end",
     "instance (C 2) let other v = true end",
     "instance (C 2) let run v = true let run w = false end",
     inst ++ " instance (C 1) let run v = true end",
     inst ++ " assert wrong : run [|true|]",
     inst ++ " class (D ''w) val other : vector bool ''w -> bool end assert missing : other [|true;false|]"
    ].all (fun s => rejected t (cls ++ "\n" ++ s))

#guard positive .hol && positive .isabelle
#guard negative .hol && negative .isabelle

run_cmd do
  for n in [``normalize_eq, ``erase_dictionary, ``Header.selector_correct, ``Selectors.realized,
      ``Instance.imported, ``Instance.source, ``Call.eval, ``Meaning.licensed, ``Meaning.realizes,
      ``Meaning.lowers, ``Meaning.denotes, ``jobs, ``standard_meaning, ``interpreted] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext, ``Quot.sound, ``Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {n}"

end Silmaril.Logic.Lem.Numeric.Class.Tests
