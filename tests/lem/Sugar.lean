module

import Silmaril.Logic.Lem.Sugar.MaybeBlock.Defs
import Silmaril.Logic.Lem.Sugar.Adapter.Standard
meta import Silmaril.Logic.Lem.Sugar.MaybeBlock.Defs
meta import Silmaril.Logic.Lem.Sugar.Adapter.Standard
meta import Silmaril.Logic.Lem.Sugar.Standard.Logical.Backend

/-! The pinned collection examples use a single ground numeral interpretation.
This fixture admits a numeral only at an independently determined nat type. -/

open Silmaril.Logic.Lem Core Elaboration

private abbrev carriers := TypeModel.unit.bind Sugar.Sets.head Sugar.Sets.meaning

private def probes {r inputs} (d : DevelopmentWith r carriers inputs) : Check (List (List Bool)) := do
  let name := fun s => ({span := default, val := s} : Surface.Name)
  let _ := carriers
  let M : Model d.world.frag := d.world.runtimeAt d.files.extension.types_eq
  [52,54,55,56].mapM fun (n : Nat) => do
    let e ← d.exported ⟨name "Sample", [name ("test" ++ toString n)]⟩ (Sugar.Sets.ty .nat)
    let p : Nat → Bool := cast (Sugar.Sets.carrier (Sugar.Sets.realizes_bind TypeModel.unit) Fin.elim0 .nat)
      (e.term.value M Fin.elim0)
    return [0,1,2,3].map p

-- The second unrestricted binder in test58 has no use that fixes its type.
private def profile : Sugar.Adapter.Profile where
  hints _ _ src x :=
    match src.val with
    | .quant false [.name _, .name unused] _ => if x == unused then some .bool else none
    | _ => none

private def check (target : Surface.Target) (source : String) : Bool :=
  let c := Sugar.Adapter.standard target (Sugar.Sets.realizes_bind TypeModel.unit) profile
  let hooks := ((Sugar.MaybeBlock.numbers target).combine c rfl).hooks
  let results := (linkSourcesWith _ _ hooks [("sample.lem", source)]).bind fun d =>
    (probes d.development).map fun sets => (d.development.claims.map Claim.run, sets)
  let one := [false,true,false,false]
  let both := [false,true,true,false]
  results.toOption == some ([true,true,true,false,true,false,false,true,true,true,true,true], [both,one,one,both])

-- The standard linker installs the instances and interprets the scalar
-- declarations at their exact keys.
private def imports : Sources := [
  ("pervasives_extra.lem", "include import Num type maybe 'a = Nothing | Just of 'a"),
  ("num.lem", "
    class inline (Numeral 'a) val fromNumeral : numeral -> 'a end
    val natFromNumeral : numeral -> nat
    instance (Numeral nat) let fromNumeral n = natFromNumeral n end
    val natLess : nat -> nat -> bool
    val natAdd : nat -> nat -> nat
    class (NumAdd 'a) val (+) : 'a -> 'a -> 'a end
    instance (NumAdd nat) let (+) = natAdd end")]

private def readLists {r D inputs} (keys : List String) (d : DevelopmentWith r D inputs) :
    Check (List (List Nat)) := do
  let _ := d.world.types
  let name := fun s => ({span := default, val := s} : Surface.Name)
  keys.mapM fun key => do
    let e ← d.exported ⟨name "Blocks", [name key]⟩ (.list .nat)
    return e.term.value d.world.runtime Fin.elim0

private def blocks (target : Surface.Target) (source : String) (keys : List String) :=
  (Standard.linkSources target (("blocks.lem", source) :: imports)).bind fun d =>
    readLists keys d.development

-- Choose the existing carrier point for this run only. The completion
-- is an unnamed primitive. M.return and M.bind come from the source.
private def completed (target : Surface.Target) (source client : String) (keys : List String) :
    Check (List (List Nat)) :=
  (parseSources (("do_notation.lem",source) :: ("blocks.lem",client) :: imports)).bind fun fs =>
    (Standard.prepare target fs).bind fun p =>
      let hooks := (Sugar.Standard.cases p Silmaril.Logic.HOL.Pointed.point).hooks
      (linkFilesWith _ _ hooks fs).bind fun d => do
        let maybe := Ty.named (n := 1) ⟨["Pervasives_extra"],"maybe",1,0⟩ Fin.elim0 (fun _ => .param 0)
        for k in ["test2","test3"] do
          let some v := d.world.lookup ["Do_notation",k] | reject default s!"missing {k}"
          unless v.1 = ⟨1,maybe⟩ do reject default s!"lost polymorphism in {k}"
        readLists keys d

private def rejection (target : Surface.Target) (source : String) : Option String :=
  match Standard.linkSources target (("blocks.lem", source) :: imports) with
  | .error e => if e.span.start.file == "blocks.lem" then some e.message else none
  | .ok _ => none

-- The pattern scheme constrains the initially empty or polymorphic
-- domain. Only the shared resolver may interpret the constructor.
private def imported (target : Surface.Target) : Check (List Bool) :=
  let client := "open import Pervasives_extra module X = Pervasives_extra
    assert empty : exists (X.Just b MEM []). b
    assert skip : forall (Just b IN {Nothing}). b
    assert hit : exists (Just b IN {Nothing;Just true}). b"
  (Standard.linkSources target imports).bind fun base =>
    (Standard.linkAfter base [("client.lem", client)]).map fun d => d.development.claims.map Claim.run

#guard [Surface.Target.hol, .isabelle].all fun t => (imported t).toOption == some [false, true, true]

-- A later use can fix the type of an overloaded numeral in an earlier
-- tuple even when the second name is subsequently shadowed.
private def numbered := "open import Num
  module L = struct
    type t 'a = list 'a
    val return : forall 'a. 'a -> list 'a
    let return x = [x]
    val bind : forall 'a 'b. list 'a -> ('a -> list 'b) -> list 'b
    let bind xs f = [y | forall (x MEM xs) (y MEM f x) | true]
  end
  val values : list nat
  let values = do L (x,y) <- [(1,true);(2,false)]; z <- [x];
    y <- [if y then 3 else z]; in [x;y;z] end"

#guard [Surface.Target.hol, .isabelle].all fun t =>
  (blocks t numbered ["values"]).toOption == some [[1,3,1,2,2,2]]

-- A rigid result fixes the argument of a polymorphic head. A constant
-- result supplies no evidence for an otherwise ambiguous numeral.
private def boxed := "open import Num
  val box : forall 'a. 'a -> list 'a
  let box x = [x]
  val pairs : list (nat * bool)
  let pairs = box (1,true)
  val values : list nat
  let values = [n | forall ((n,b) MEM pairs) | b]"

#guard [Surface.Target.hol, .isabelle].all fun t =>
  (blocks t boxed ["values"]).toOption == some [[1]] &&
  (rejection t (boxed.replace "(1,true)" "(true,1)")).isSome &&
  (rejection t "open import Num let ignore x = true assert bad : ignore 1").isSome

-- String_extra.lem:138. The selected inline body returns EQ even for
-- different strings. Its declared type constrains both outer parameters.
private def comparison : Sources := [
  ("basic_classes.lem", "
    type ordering = LT | EQ | GT
    let orderingIsLess r = (match r with LT -> true | _ -> false end)"),
  ("string_extra.lem", "open import Basic_classes
    val stringCompare : string -> string -> ordering
    let inline stringCompare x y = EQ
    let stringLess x y = orderingIsLess (stringCompare x y)
    assert less : stringLess \"a\" \"b\"")]

#guard [Surface.Target.hol, .isabelle].all fun t =>
  ((Standard.linkSources t comparison).map fun d => d.development.claims.map Claim.run).toOption ==
    some [false]

-- The unmodified collection definitions in tests/backends/exps.lem use
-- Num's overloaded +, the standard Set.union and ground comparisons.
private def collectionImports : Sources := [
  ("basic_classes.lem", "open import Num
    type ordering = LT | EQ | GT
    class (SetType 'a) val {ocaml;coq} setElemCompare : 'a -> 'a -> ordering end
    instance (SetType nat)
      let setElemCompare x y = if natLess x y then LT else if natLess y x then GT else EQ
    end"),
  ("set.lem", "open import Basic_classes
    val (union) : forall 'a. SetType 'a => set 'a -> set 'a -> set 'a")] ++ imports

private def checkCollections (t : Surface.Target) (source : String) : Check Bool :=
  (Standard.linkSources t (("exps.lem", source) :: collectionImports)).bind fun linked => do
    let d := linked.development
    let _ := linked.prepared.types
    let M := d.world.runtimeAt d.files.extension.types_eq
    let name := fun s => ({span := default, val := s} : Surface.Name)
    let get : Nat → (ty : Ty 0) → Check (Val Fin.elim0 ty) := fun n ty => do
      let ref ← d.exported ⟨name "Exps", [name ("test" ++ toString n)]⟩ ty
      return ref.term.value M Fin.elim0
    let sets : List (Nat × List Nat) :=
      [(23,[1,2,3]), (24,[1,2,3]), (25,[1]), (26,[2,3]), (27,[]), (28,[2,3,4,5]),
       (32,[1]), (33,[1]), (42,[]), (43,[]), (44,[]), (45,[]), (59,[])]
    for (n, expected) in sets do
      let s ← get n (Sugar.Sets.ty .nat)
      let mem : Nat → Bool := cast (Sugar.Sets.carrier linked.prepared.sets Fin.elim0 .nat) s
      unless (List.range 25).filter mem == expected do return false
    let lists : List (Nat × List Nat) :=
      [(29,[2,3,3,4,4,5]), (52,[1]), (53,[1]), (54,[]), (55,[]), (56,[]), (57,[]), (58,[])]
    for (n, expected) in lists do
      let xs : List Nat ← get n (.list .nat)
      unless xs == expected do return false
    let pairs : List (List Nat × Nat) ← get 31 (.list (.prod (.list .nat) .nat))
    unless pairs == [([1,2],1),([1,2],2),([3,4],3),([3,4],4)] do return false
    for n in [34,35,36,37,39,40,41,46,47,48,49,60,78,79,80] do
      let truth : Bool ← get n .bool
      unless truth == ![35,36,37,39,41,79].contains n do return false
    let nested : List (List Nat) → Bool ← get 71 (.arr (.list (.list .nat)) .bool)
    return nested [] && nested [[1,2],[],[4]] && !nested [[1],[5]]

-- The second restriction sees every row, including rows different
-- from the first one. A zip would make the two negative probes true.
private def checkPatterns (t : Surface.Target) (source : String) : Check Bool :=
  let client := "open import Patterns
    let compare (z : bool * bool) (x : bool) (y : bool) =
      match z with (a,b) -> if a then x else if b then y else false end
    let first (z : bool * bool) (x : bool) =
      match z with (a,b) -> if a then x else true end
    assert natEmpty : test47
    assert variantEmpty : test48
    assert recordEmpty : test49
    assert warnEmpty : test0
    assert same : test54 compare [(true,false)]
    assert cross : test54 compare [(true,false);(false,true)]
    assert same1 : test55 first [(true,false)]
    assert cross1 : test55 first [(true,false);(false,true)]"
  (Standard.linkSources t (("patterns.lem",source) :: imports)).bind fun d =>
    (Standard.linkAfter d [("consumer.lem",client)]).map fun a =>
      a.development.claims.map Claim.run == [true,true,true,true,true,false,true,false]

private def needsFull (t : Surface.Target) (source : String) : Bool :=
  match Standard.linkSources t (("exps.lem", source) :: collectionImports) with
  | .error e => e.span.start.file == "exps.lem" && e.message == "full quantification is unavailable at this type"
  | .ok _ => false

-- The signature may solve a binder type even if no dictionary is
-- installed. In that case the actual use must still fail.
#guard [Surface.Target.hol, .isabelle].all fun t =>
  let src := "open import Num
    class (Missing 'a) val op : 'a -> 'a -> 'a end
    let xs = [op (1:nat) m | forall (m MEM [1]) | true]"
  rejection t src == some "missing dictionary or exhausted class search"
