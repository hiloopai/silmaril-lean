module

import Silmaril.Logic.Lem.Standard.Defs
meta import Silmaril.Logic.Lem.Standard.Defs

/-! # Generated joins at the Standard file entry points -/

namespace Silmaril.Logic.Lem.Indreln.Source.Adapter.Schedule.Tests

open Elaboration

-- Copy cannot enumerate two unbound variables. Pick supplies y,
-- then Copy supplies z. The children of both_witness keep their source order.
public def group := "indreln
  [Pick : bool -> bool -> bool witness type PW; check pcheck;
      pick : input -> output -> list PW]
  and [Copy : bool -> bool -> bool witness type CW; check ccheck;
      copy : input -> output -> list CW]
  and [Join : bool -> bool -> bool witness type JW; check jcheck;
      rows : input -> output -> list JW; first : input -> output -> option]
  no : forall x. x ==> Pick x false
  and yes : forall x. x ==> Pick x true
  and same : forall x. x ==> Pick x true
  and ident : forall x. true ==> Copy x x
  and both : forall x y z. Copy y z && Pick x y ==> Join x z"

private def client := "open import A
  let all = rows true
  let missing = rows false
  let head = first true
  let none = first false
  let validate = jcheck
  let bad = jcheck (both_witness true true true (ident_witness false) (yes_witness true))
  assert existsRow : Join true false
  lemma another : Join true true
  assert absent : Join false true"

private def read (w : World) (x : String) (a : Core.Ty 0) : Check (@Core.Val 0 w.types Fin.elim0 a) := do
  let some ⟨s, c⟩ := w.lookup ["B", x] | reject default ("missing " ++ x)
  if h : s = ⟨0, a⟩ then return w.runtime _ (h ▸ c) Fin.elim0
  else reject default ("wrong type for " ++ x)

private def exercise (t : Surface.Target) : Check Bool :=
  (Standard.linkSources t [("a.lem", group)]).bind fun a =>
  (Standard.linkAfter a [("b.lem", client)]).bind fun d => do
  let w := d.development.world
  let jw := named ["A"] "JW" (n := 0)
  let row := Core.Ty.prod .bool jw
  let pair := Core.Ty.prod .bool .bool (n := 0)
  let all ← read w "all" (.list row)
  let missing ← read w "missing" (.list row)
  let validate ← read w "validate" (.arr jw (maybeTy pair))
  let bad ← read w "bad" (maybeTy pair)
  let first ← read w "head" (maybeTy .bool)
  let noneRow ← read w "none" (maybeTy .bool)
  let some r := d.prepared.results? | reject default "missing result carriers"
  let eq : w.types = d.prepared.types := d.development.files.extension.types_eq
  let R : Results w.types := eq.symm ▸ r
  let value : _ → Option (Bool × Bool) := (R.maybeAt Fin.elim0 pair).symm
  let opt : _ → Option Bool := (R.maybeAt Fin.elim0 .bool).symm
  return d.development.claims.map Claim.run == [true, true, false] &&
    (all.map fun (x, _) => x) == [false, true, true] &&
    all.all (fun (x, u) => value (validate u) == some (true, x)) &&
    missing.isEmpty && (value bad).isNone && opt first == some false && (opt noneRow).isNone

#guard [Surface.Target.hol, .isabelle].all fun t => (exercise t).toOption == some true

-- An intermediate of infinite type appears only in the body. Neither
-- finite Boolean saturation nor the old ground coverage test can apply.
private def infinite := "indreln
  [Copy : nat -> nat -> bool witness type CW; check chk;]
  and [Join : nat -> nat -> bool witness type JW; check checkJoin;
      rows : input -> output -> list]
  ident : forall x. true ==> Copy x x
  and both : forall x y z. Copy y z && Copy x y ==> Join x z"

private def natural (t : Surface.Target) : Check Bool :=
  (Standard.linkSources t [("a.lem", infinite), ("b.lem",
    "open import A let all = rows let holds = Join")]).bind fun d => do
  let w := d.development.world
  let rows : Nat → List Nat ← read w "all" (.arr .nat (.list .nat))
  let holds : Nat → Nat → Bool ← read w "holds" (.arr .nat (.arr .nat .bool))
  return rows 12345 == [12345] && holds 12345 12345 && !holds 12345 17

#guard [Surface.Target.hol, .isabelle].all fun t => (natural t).toOption == some true

private def run (text : String) : Check (List Bool) :=
  (Standard.linkSources .hol [("a.lem", text)]).map fun d => d.development.claims.map Claim.run

-- Repeated outputs and guards with dependencies are checked at the
-- recovered assignment. The inconsistent row cannot escape as a witness.
private def repeated := "indreln
  [Pair : bool -> bool -> bool] and [Good : bool -> bool; rows : output -> list]
  ok : forall. true ==> Pair true true
  and wrong : forall. true ==> Pair true false
  and off : forall. true ==> Pair false false
  and diag : forall x. Pair x x && x ==> Good x
  assert yes : Good true assert no : Good false
  assert only : match rows with [b] -> b | _ -> false end"

#guard (run repeated).toOption == some [true, false, true]

-- A pure scheduled mode still has to return exactly one answer on every input.
private def pureGroup := "indreln
  [P : bool -> bool -> bool] and [Q : bool -> bool -> bool; f : input -> output]
  p : forall x. true ==> P x x
  and q : forall x y. P x y ==> Q x y
  assert yes : f true assert no : f false"

#guard (run pureGroup).toOption == some [true, false]

-- A recursive mode. The false input only enables the base rule.
-- Removing the guard leaves the predicates finite but the generator cyclic.
private def recursiveGroup := "indreln [R : bool -> bool -> bool; rows : input -> output -> list]
  base : forall. true ==> R false true
  and step : forall x y. x && R false y ==> R x y
  assert found : match rows true with [b] -> b | _ -> false end"

#guard (run recursiveGroup).toOption == some [true]

private def fails (text reason : String) : Bool :=
  match run text with
  | .error e => e.message.contains reason
  | .ok _ => false

#guard fails (pureGroup.replace "true ==>" "x ==>") "singleton"
#guard fails (recursiveGroup.replace "x && R" "R") "termination"
#guard fails (infinite.replace "Copy x y" "Copy z y") "mode"
#guard fails (group.replace "forall x y z" "forall x (y:nat) z") "inconsistent"
#guard fails (group.replace "forall x y z" "forall x z") "y"

-- External predicates are guards. They need no public functions or witness
-- types. Duplicate earlier proofs do not duplicate the new witness.
private def earlierSource := "module Nested = struct
  indreln [P : nat -> bool -> bool]
  all : forall n y. true ==> P n y
  and dup : forall n. true ==> P n true
  end"

private def laterSource := "import A
  module Alias = A.Nested
  indreln [Q : nat -> bool -> bool witness type W; check verify;
    rows : input -> output -> list W]
  ext : forall n y z. Alias.P n y && Alias.P n z ==> Q n z"

private def crossBlock (t : Surface.Target) (restrict : Bool) : Check Bool :=
  let earlier := if restrict then earlierSource.replace "true ==> P n y" "y ==> P n y" else earlierSource
  (Standard.linkSources t [("a.lem", earlier), ("b.lem", laterSource)]).bind fun d => do
    let w := d.development.world
    let wit := named ["B"] "W" (n := 0)
    let pair := Core.Ty.prod .nat .bool (n := 0)
    let rows ← read w "rows" (.arr .nat (.list (.prod .bool wit)))
    let verify ← read w "verify" (.arr wit (maybeTy pair))
    let ctor ← read w "ext_witness" (.arr .nat (.arr .bool (.arr .bool wit)))
    let some r := d.prepared.results? | reject default "missing result carriers"
    let R : Results w.types := d.development.files.extension.types_eq.symm ▸ r
    let checkRow : _ → Option (Nat × Bool) := fun x => (R.maybeAt Fin.elim0 pair).symm (verify x)
    let xs := rows (12345 : Nat)
    let expected := if restrict then [true] else [false, true, false, true]
    return (xs.map fun (y, _) => y) == expected &&
      xs.all (fun (z, v) => checkRow v == some (12345, z)) &&
      checkRow (ctor (9 : Nat) true false) == (if restrict then none else some (9, false))

#guard [Surface.Target.hol, .isabelle].all fun t =>
  [false, true].all fun b => (crossBlock t b).toOption == some true

-- Exhaustive inversion over a Boolean local even when the head erases
-- information. No fictitious injectivity of the earlier function.
private def erase := "val erase : bool -> bool let erase x = true
  indreln [R : bool -> bool -> bool; back : input -> output -> list]
  er : forall x. true ==> R (erase (erase x)) x
  assert both : match back true with [false; true] -> true | _ -> false end
  assert miss : match back false with [] -> true | _ -> false end"

#guard (run erase).toOption == some [true, true]
#guard fails "indreln [P : nat -> bool] p : forall n. true ==> P n
  indreln [R : nat -> bool; rows : output -> list] c : forall n. P n ==> R n" "termination"

-- A nominal nat in an imported module shadows the predefined spelling
-- only inside the open. Later datatype fields follow the same resolver.
private def localNat := "type nat = Z | S of nat
    type box = Box of nat
    val pred : nat -> nat
    let pred n = match n with Z -> Z | S m -> m end
    let b = Box (pred (S Z))
    assert localNominal : match b with Box Z -> true | _ -> false end"
private def scopes := "import Peano Num
    val id : nat -> nat
    let id n = n
    val z : Peano.nat
    let z = Peano.Z
    module Inner = struct
      open Peano
      val v : nat
      let v = Z
      type pack = Pack of nat
      let p = Pack v
    end
    val f : nat -> nat
    let f n = id n
    assert got : match Inner.p with Inner.Pack Peano.Z -> true | _ -> false end"

private def scopedNat (t : Surface.Target) (suffix : String) :=
  (Standard.linkSources t [("client.lem", scopes ++ suffix), ("peano.lem", localNat),
    ("num.lem", "val natLess : nat -> nat -> bool")]).map fun d => d.development.claims.map Claim.run

#guard [Surface.Target.hol, .isabelle].all fun t =>
  (scopedNat t "").toOption == some [true, true] &&
    !(scopedNat t " let bad = id z").isOk &&
    !(scopedNat t " open Peano let bad = Num.natLess Z Z").isOk

-- The specification was frozen before the open. Untyped matches
-- still use Core naturals. A typed scrutinee or arm sees Peano.nat.
private def repeatAfterOpen := "import Peano
    val (::) : forall 'a. 'a -> list 'a -> list 'a
    val replicate : forall 'a. nat -> 'a -> list 'a
    open Peano
    let rec replicate n x =
      match n with
        | 0 -> []
        | n' + 1 -> x :: replicate n' x
      end"

private def checkMatch (t : Surface.Target) (text : String) :=
  (Standard.linkSources t [("list.lem", text), ("peano.lem", localNat)]).map fun _ => true

private def wrongMatch (t : Surface.Target) (text : String) :=
  match checkMatch t text with
  | .ok _ => false
  | .error e => e.message.contains "disjoint literal"

#guard [Surface.Target.hol, .isabelle].all fun t =>
  (checkMatch t repeatAfterOpen).isOk &&
    wrongMatch t (repeatAfterOpen.replace "match n with" "match (n:nat) with") &&
    wrongMatch t (repeatAfterOpen.replace "0 ->" "(0:nat) ->")

end Silmaril.Logic.Lem.Indreln.Source.Adapter.Schedule.Tests
