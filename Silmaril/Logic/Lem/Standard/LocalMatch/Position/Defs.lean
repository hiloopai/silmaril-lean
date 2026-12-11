module

public import Silmaril.Logic.Lem.Recursion.Examples.Machine.Input
public import Silmaril.Logic.Lem.Standard.Defs

/-! # Unsigned FIFO helpers from the PPC example

Lines 1 and 151–202 of examples/ppcmem-model/machineDefUtils.lem at
Lem 3802cb04b53d5f1096a464e51ecbfb2a750a7ccd. See NOTICES/Lem/LICENSE.
The small test scope uses library excerpts, local natural equality and
comparison, and a conflicting List.take. The client is new.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.LocalMatch.Position
open Elaboration

def excerpt (file : String) := (Recursion.Examples.Machine.sources.lookup (file ++ ".lem")).getD ""

def fifo := "open import Pervasives_extra
(*: \\subsection{Lists as FIFO's} :*)
let add_event l e =
      List.(++) l ([e])

let add_events l es =
      List.(++) l es

let rec pos_in' l e (acc : nat) =
       match l with
       | [] -> Nothing
       | e1::l' -> if e = e1 then Just acc else pos_in' l' e (acc+1)
       end

let pos_in l e =
       pos_in' l e 0

let pos_before l e n =\x20
    match pos_in l e with
    | Just m -> m < n
    | Nothing -> false
    end

let pos_after l e n =\x20
    match pos_in l e with
    | Just m -> m >= n
    | Nothing -> false
    end

let ordered_before_in l e1 e2 =
       match (pos_in l e1,pos_in l e2) with
       | (Just n1,Just n2) -> n1 < n2
       | _ -> false
       end

let ordered_between_in l e3 e1 e2 =
       match (pos_in l e3,pos_in l e1,pos_in l e2) with
       | (Just n3,Just n1,Just n2) -> n1 < n3 && n3 < n2
       | _ -> false
       end

let rec take (n : nat) l acc =\x20
  if n = 0 then (reverse acc, l) else
  match l with\x20
  | [] -> (reverse acc, l)
  | h :: t -> take (n - 1) t (h :: acc)
  end

let insert_at_nth l n e =
  let len = length l in
  if len <= n then List.(++) l ([e])\x20
  else let (fst,snd) = take n l [] in
  List.(++) fst (e :: snd)"

/-- A small executable scope without the mathematical equality override. -/
def inputs (body : String) : Sources := [
  ("basic_classes.lem", "class ( Eq 'a )
  val (=) [`isEqual`] : 'a -> 'a -> bool
  val (<>) [`isInequal`] : 'a -> 'a -> bool
end
type ordering = LT | EQ | GT
class ( Ord 'a )\x20
  val compare                 : 'a -> 'a -> ordering
  val (<)  [`isLess`]         : 'a -> 'a -> bool
  val (<=) [`isLessEqual`]    : 'a -> 'a -> bool
  val (>)  [`isGreater`]      : 'a -> 'a -> bool
  val (>=) [`isGreaterEqual`] : 'a -> 'a -> bool\x20
end"),
  ("num.lem", "open import Basic_classes\n" ++ excerpt "num" ++ "
val natLess : nat -> nat -> bool
let natEq (a : nat) (b : nat) = if natLess a b then false else if natLess b a then false else true
instance (Eq nat)
  let (=) = natEq
  let (<>) a b = if natEq a b then false else true
end
val natLessEqual : nat -> nat -> bool
val natGreater : nat -> nat -> bool
val natGreaterEqual : nat -> nat -> bool
let natCompare (a : nat) (b : nat) = if natLess a b then LT else if natLess b a then GT else EQ
instance (Ord nat)
  let compare = natCompare
  let (<) = natLess
  let (<=) = natLessEqual
  let (>) = natGreater
  let (>=) = natGreaterEqual
end"),
  ("maybe.lem", excerpt "maybe"),
  ("bool.lem", "val (&&) [`and`] : bool -> bool -> bool
let (&&) b1 b2 = match (b1, b2) with
  | (true, true) -> true
  | _ -> false
end"),
  ("list.lem", "open import Num\n" ++ excerpt "list" ++ "
val length : forall 'a. list 'a -> nat
let rec length l =
  match l with
    | [] -> 0
    | x :: xs -> length xs + 1
  end
val (++) : forall 'a. list 'a -> list 'a -> list 'a (* originally append *)
let rec (++) xs ys = match xs with
                     | [] -> ys
                     | x :: xs' -> x :: (xs' ++ ys)
                   end"),
  ("pervasives_extra.lem", "include import Basic_classes List Maybe Num Bool"),
  ("machineDefUtils.lem", body)]

def client := "open import Pervasives_extra MachineDefUtils
val xs : list nat
let xs = [2; 4; 6; 2]
let first = match pos_in xs 2 with Just i -> i = 0 | Nothing -> false end
let missing = match pos_in xs 3 with Just i -> true | Nothing -> false end
let before = pos_before xs 4 1
let after = pos_after xs 4 1
let absent = pos_after xs 3 0
let precedes = ordered_before_in xs 2 6
let ties = ordered_before_in xs 4 4
let between = ordered_between_in xs 4 2 6
let reversed = ordered_between_in xs 4 6 2
let not_found = ordered_between_in xs 4 2 3
let front = insert_at_nth xs 0 1
let mid = insert_at_nth xs 2 5
let past = insert_at_nth xs 9 7
let at_end = insert_at_nth xs 4 9
"

def signatures : List (String × Classes.Qualified) :=
  let a : Core.Ty 1 := .param 0
  let l := Core.Ty.list a
  let eq := fun ty => Classes.Qualified.mk ⟨1, ty⟩ [⟨Library.Lists.eqClass, 0⟩]
  let before := eq (l.arr (a.arr (.arr .nat .bool)))
  [("pos_in", eq (l.arr (a.arr (Library.Structural.Maybe.ty .nat)))),
   ("pos_before", before), ("pos_after", before),
   ("ordered_before_in", eq (l.arr (a.arr (a.arr .bool)))),
   ("ordered_between_in", eq (l.arr (a.arr (a.arr (a.arr .bool))))),
   ("insert_at_nth", ⟨⟨1, l.arr (.arr .nat (a.arr l))⟩, []⟩)]

def key (x : String) : Elaboration.Key := ["MachineDefUtils", x]

/-- A definition in the selected link. The expansion agrees with the
public symbol at every assignment by `saved.agrees`. -/
structure Linked {r D fs} (b : DevelopmentWith r D fs) (info : Classes.Adapter.Inventory)
    (x : String) (q : Classes.Qualified) where
  publicKey : (publicNames b.exports).Resolves (key x) (key x)
  saved : SavedBody b.world.runtime b.world.lookup (key x)
  scheme : saved.scheme = q.lower
  recorded : info.context.qualified.lookup (key x) = if q.needs.isEmpty then none else some q

def definition? {r D fs} (b : DevelopmentWith r D fs) (info : Classes.Adapter.Inventory)
    (x : String) (q : Classes.Qualified) : Option (Linked b info x q) := do
  let k := key x
  let ⟨z, hz⟩ ← ((publicNames b.exports).resolve default k).toOption
  let v ← b.world.bodyAt k
  if ok : z = k ∧ v.scheme = q.lower ∧
      info.context.qualified.lookup k = (if q.needs.isEmpty then none else some q) then
    return ⟨(congrArg ((publicNames b.exports).Resolves k) ok.1).mp hz, v, ok.2.1, ok.2.2⟩
  else none

def inspect {t r fs} (p : Standard.Prepared t) (std : Component p.rules r p.types)
    (b : DevelopmentWith r p.types fs) : Check Unit := do
  let info := Classes.Adapter.inventory ((p.classes.trans std).readNotes b.files.extension.rules_eq)
    (publicNames b.exports)
  for (x,q) in signatures do
    unless (definition? b info x q).isSome do reject default s!"wrong scheme or missing body for {x}"

def results {r D fs} (b : DevelopmentWith r D fs) : Check (List Bool × List (List Nat)) := do
  let flags ← ["first", "missing", "before", "after", "absent", "precedes", "ties", "between",
    "reversed", "not_found"].mapM fun name => do
      let _ := b.world.types
      let u ← b.exported ⟨⟨default, "Client"⟩, [⟨default, name⟩]⟩ .bool
      return (u.term.value b.world.runtime Fin.elim0 : Bool)
  let lists ← ["front", "mid", "past", "at_end"].mapM fun name => do
    let _ := b.world.types
    let u ← b.exported ⟨⟨default, "Client"⟩, [⟨default, name⟩]⟩ (.list .nat)
    return (u.term.value b.world.runtime Fin.elim0 : List Nat)
  return (flags, lists)

def expected : List Bool × List (List Nat) :=
  ([true, false, false, true, false, true, false, true, false, false],
   [[1,2,4,6,2], [2,4,5,6,2], [2,4,6,2,7], [2,4,6,2,9]])

def run (t : Surface.Target) (body : String) : Check (List Bool × List (List Nat)) :=
  (linkSources t (inputs body)).bind fun b => do
    inspect b.prepared (.refl _) b.development
    (linkAfter b [("client.lem",client)]).bind fun c => results c.development

end Silmaril.Logic.Lem.Standard.LocalMatch.Position
