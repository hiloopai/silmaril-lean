module

import Silmaril.Logic.Lem.Library.Collections.Ordered.Finite.Thms
import Silmaril.Logic.Lem.Library.Collections.Ordered.Lex.Thms
meta import Silmaril.Logic.Lem.Library.Collections.Ordered.Lex.Thms
import Silmaril.Logic.Lem.Shallow.Batch
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Standard.Carriers

/-! # The selected Set_extra comparison on a checked source slice

Reduced imports, original comparison bodies from rems-project/lem
3802cb04b53d5f1096a464e51ecbfb2a750a7ccd. See NOTICES/Lem/LICENSE.
-/

namespace Silmaril.Logic.Lem.Library.Collections.Ordered.Consumer
open Core Elaboration
open scoped Shallow
set_option maxRecDepth 60000
set_option Elab.async false

private def imports := lem_files% [
  "bool.lem" => "val not : bool -> bool
let not b = match b with
  | true -> false
  | false -> true
end",
  "basic_classes.lem" => "open import Bool
class ( Eq 'a )\x20
  val (=) [`isEqual`] : 'a -> 'a -> bool
  val (<>) [`isInequal`] : 'a -> 'a -> bool
end
val unsafe_structural_equality : forall 'a. 'a -> 'a -> bool
val unsafe_structural_inequality : forall 'a. 'a -> 'a -> bool
let unsafe_structural_inequality x y = not (unsafe_structural_equality x y)
default_instance forall 'a. (Eq 'a)\x20
  let (=) = unsafe_structural_equality
  let (<>) = unsafe_structural_inequality
end
let inline {hol;isabelle} (=)  = unsafe_structural_equality
let inline {hol;isabelle} (<>) = unsafe_structural_inequality
type ordering = LT | EQ | GT
val orderingEqual : ordering -> ordering -> bool
let inline ~{ocaml;coq} orderingEqual = unsafe_structural_equality
instance (Eq ordering)\x20
  let (=) = orderingEqual
  let (<>) x y = not (orderingEqual x y)
end",
  "list.lem" => "open import Basic_classes
val lexicographicCompareBy : forall 'a. ('a -> 'a -> ordering) -> list 'a -> list 'a -> ordering

let rec lexicographicCompareBy cmp l1 l2 = match (l1,l2) with
  | ([], []) -> EQ
  | ([], _::_) -> LT
  | (_::_, []) -> GT
  | (x::xs, y::ys) -> begin
      match cmp x y with\x20
        | LT -> LT
        | GT -> GT
        | EQ -> lexicographicCompareBy cmp xs ys
      end
    end
end
declare termination_argument lexicographicCompareBy = automatic
declare {ocaml;hol} rename function lexicographicCompareBy = lexicographic_compare"]

private def source := lem_files% [
  "set_extra.lem" => "open import Basic_classes List
val toOrderedListBy : forall 'a. ('a -> 'a -> bool) -> set 'a -> list 'a
declare isabelle target_rep function toOrderedListBy = `ordered_list_of_set`
declare hol      target_rep function toOrderedListBy = `ARB`
val setCompareBy: forall 'a. ('a -> 'a -> ordering) -> set 'a -> set 'a -> ordering
let {isabelle;hol} setCompareBy cmp ss ts =
  let ss' = toOrderedListBy (fun x y -> cmp x y = LT) ss in
  let ts' = toOrderedListBy (fun x y -> cmp x y = LT) ts in
    lexicographicCompareBy cmp ss' ts'"]

private def files := imports.append source

private def factory : Key := (orderingEq? imports.val).get (by lem_rfl)

private def checked {r D fs} (b : DevelopmentWith r D fs) : Bool :=
  (validate? b.world (by rw [b.files.extension.rules_eq]; rfl) factory).isSome

-- These variants still link. The checker must inspect the EQ continuation,
-- the GT result and the original tag order, even at unused branches.
private def recognized (t : Surface.Target) (old new : String) : Option Bool := do
  let ss := (fun {ss} (_ : Shallow.Parsed ss) => ss) imports
  let (_, list) ← ss[2]?
  let rows := [("basic_classes.lem", "type ordering = LT | EQ | GT"), ("list.lem", list)]
  let .ok d := Standard.linkSources t (rows.map fun (k,x) => (k, x.replace old new)) | none
  return (Standard.VerifiedTargets.Emitted.Order.inputs? d).any fun T => (Lex.check? T).isSome

#guard [Surface.Target.hol, .isabelle].all fun t =>
  recognized t "GT -> GT" "GT -> GT" == some true &&
  recognized t "GT -> GT" "GT -> EQ" == some false &&
  recognized t "cmp xs ys" "cmp xs l2" == some false &&
  recognized t "LT | EQ | GT" "EQ | LT | GT" == some false

noncomputable section

private def prepared := (Shallow.success (Standard.prepare .hol files.val (profile := Standard.mathematical .hol))
  (by lem_rfl)).val

private def hol := files.link _ _ (adapter prepared finite).hooks (by lem_rfl)

private def isaPlan := (Shallow.success
  (Standard.prepare .isabelle files.val (profile := Standard.mathematical .isabelle)) (by lem_rfl)).val

private def isa := files.start isaPlan (by lem_rfl)

-- Both operand orders typecheck. Only the original order satisfies the saved-body rule.
private def reversed := lem_files% [
  "set_extra.lem" => "open import Basic_classes List
val toOrderedListBy : forall 'a. ('a -> 'a -> bool) -> set 'a -> list 'a
declare isabelle target_rep function toOrderedListBy = `ordered_list_of_set`
declare hol      target_rep function toOrderedListBy = `ARB`
val setCompareBy: forall 'a. ('a -> 'a -> ordering) -> set 'a -> set 'a -> ordering
let {isabelle;hol} setCompareBy cmp ss ts =
  let ss' = toOrderedListBy (fun x y -> cmp x y = LT) ss in
  let ts' = toOrderedListBy (fun x y -> cmp x y = LT) ts in
    lexicographicCompareBy cmp ts' ss'"]

private def bad := (imports.append reversed).start isaPlan (by lem_rfl)

example : checked bad.development = false := by lem_rfl

private def checkHol : Checked hol.development.world factory :=
  (validate? _ (by rw [hol.development.files.extension.rules_eq]; rfl) factory).get (by lem_rfl)

private def checkIsa : Checked isa.development.world factory :=
  (validate? _ (by rw [isa.development.files.extension.rules_eq]; rfl) factory).get (by lem_rfl)

private def orderH := (Lex.holInputs? prepared finite hol.development).get (by lem_rfl)
private def orderI := (Standard.VerifiedTargets.Emitted.Order.inputs? isa).get (by lem_rfl)
private def lexH := (Lex.check? orderH).get (by lem_rfl)
private def lexI := (Lex.check? orderI).get (by lem_rfl)

attribute [local irreducible] hol isa checkHol checkIsa orderH orderI lexH lexI

variable (δ : TyEnv 1)

private theorem carriers {t r fs} (p : Standard.Prepared t) (b : DevelopmentWith r p.types fs) :
    Carriers b.world.types := b.files.extension.types_eq.symm ▸ p.carriers

private theorem hol_step {p : Standard.Prepared .hol} {fs k}
    (b : DevelopmentWith (policy p finite) p.types fs) (job : b.files.jobs.any (Client.installs .ordered))
    (v : Checked b.world k) (cmp : (δ 0).carrier → (δ 0).carrier → Label b.world) (x : (δ 0).carrier) :
    v.consumer.value δ cmp ((carriers p b).encode δ elem ∅) ((carriers p b).encode δ elem {x}) =
      v.lex.value δ cmp [] [x] := by
  erw [Checked.hol δ b job v (carriers p b)]
  simp only [Carriers.encode, Equiv.apply_symm_apply]
  erw [finite_empty, finite_singleton]; rfl

private theorem isa_step {ss k} (d : Standard.Linked .isabelle ss)
    (job : d.development.files.jobs.any (Client.installs .ordered)) (v : Checked d.development.world k)
    (cmp : (δ 0).carrier → (δ 0).carrier → Label d.development.world) (x : (δ 0).carrier) :
    let h := carriers d.prepared d.development
    v.consumer.value δ cmp (h.encode δ elem ∅) (h.encode δ elem {x}) = v.lex.value δ cmp [] [x] := by
  intro h
  have fin (s : Set (δ 0).carrier) (e : s.Finite) : (h.elts δ elem (h.encode δ elem s)).Finite := by
    erw [h.elts_encode]; exact e
  erw [Checked.isabelle δ d job v h cmp _ _ (fin ∅ (by simp)) (fin {x} (by simp))]
  erw [← finite_eq, ← finite_eq]
  simp only [Carriers.encode, Equiv.apply_symm_apply]
  erw [finite_empty, finite_singleton]

-- A tied first pair followed by strictly ordered heads exercises both
-- recursion and constructor discrimination in the actual exported operation.
private abbrev nums : TyEnv 1 := fun _ => ⟨Nat, 0⟩

private theorem numeral_lists {w : World} {k} {T : Standard.VerifiedTargets.Emitted.Order.Inputs w}
    (v : Lex.Checked T) (q : Checked w k) (on : w.rules.isSome) (xs ys : List Nat) :
    q.lex.value nums (fun x y => Lex.labels T (compare (α := Nat) x y)) xs ys =
      Lex.labels T (List.compareLex compare xs ys) := by
  rw [v.function_eq q]; exact v.encoded on nums (compare (α := Nat)) xs ys

private def lower : List Nat := [1, 2, 6]
private def upper : List Nat := [1, 3]

example : checkHol.lex.value nums (fun x y => Lex.labels orderH (compare (α := Nat) x y)) lower upper =
    Lex.labels orderH .lt :=
  numeral_lists lexH checkHol (by rw [hol.development.files.extension.rules_eq]; rfl) lower upper

example : checkIsa.lex.value nums (fun x y => Lex.labels orderI (compare (α := Nat) x y)) upper lower =
    Lex.labels orderI .gt :=
  numeral_lists lexI checkIsa (by rw [isa.development.files.extension.rules_eq]; rfl) upper lower

-- Evaluate the actual recursive list export. This works for every comparator,
-- even one that ties all elements, and distinguishes the empty ARB choice.
example (cmp : (δ 0).carrier → (δ 0).carrier → Label hol.development.world) (x : (δ 0).carrier) :
    let h := carriers prepared hol.development
    checkHol.consumer.value δ cmp (h.encode δ elem ∅) (h.encode δ elem {x}) = lt checkHol.toInputs :=
  (hol_step δ hol.development (by lem_rfl) checkHol cmp x).trans (by lem_rfl)

example (cmp : (δ 0).carrier → (δ 0).carrier → Label isa.development.world) (x : (δ 0).carrier) :
    let h := carriers isa.prepared isa.development
    checkIsa.consumer.value δ cmp (h.encode δ elem ∅) (h.encode δ elem {x}) = lt checkIsa.toInputs :=
  (isa_step δ isa (by lem_rfl) checkIsa cmp x).trans (by lem_rfl)

end
end Silmaril.Logic.Lem.Library.Collections.Ordered.Consumer
