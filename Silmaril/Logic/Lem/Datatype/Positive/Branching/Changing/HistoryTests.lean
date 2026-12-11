module

import all Silmaril.Logic.Lem.Datatype.Positive.Branching.Changing.History
import all Silmaril.Logic.Lem.Datatype.Positive.Branching.Whole
import all Silmaril.Logic.Lem.Shallow.Standard
meta import Lean.Util.CollectAxioms

/-! # Two linked files with an earlier function domain and unequal arities -/

namespace Silmaril.Logic.Lem.Datatype.Positive.Branching.Changing.HistoryTests
open Shallow
set_option maxRecDepth 60000

private def z {n : Nat} (e : n = 1) : Fin n := ⟨0, e ▸ Nat.zero_lt_one⟩

private def tuple {n} (e : n = 1) (a : Fin n → Type) (v : a (z e)) (j : Fin n) : a j := by
  subst n; exact Core.consArg v (fun j => j.elim0) j

@[simp] private theorem tuple_at {n} (e : n = 1) (a : Fin n → Type) (v : a (z e)) :
    tuple e a v (z e) = v := by subst n; rfl

section
variable {P : Profiles} {D : Core.TypeModel} {S T : Schema (described P)}
  (h : S.labels.Realizes D) (r : T.labels.Realizes D) (i : S.header.Index) (k : T.header.Index)
  (a : P.instanceAt S.header i) (b : P.instanceAt T.header k)
  (c : S.group.Tag i) (d : T.group.Tag k)
  (l : (S.group.layout i c).arity = 0) (u : (T.group.layout k d).arity = 1)
  (e : Core.Val b.2 (T.labels.argsAt k b.1 d (z u)) = SortOf P D i a)

include h r l u e
private noncomputable def visit :=
  let x := h.makeAt i a.1 a.2 c (fun j => (Fin.cast l j).elim0)
  let y := r.makeAt k b.1 b.2 d (tuple u _ (cast e.symm x))
  let v := cast e (r.selectAt k b.1 b.2 d y (z u))
  let isPack := if r.testAt k b.1 b.2 d y then true else false
  let isStop := if h.testAt i a.1 a.2 c v then true else false
  if isPack then (if isStop then true else false) else false

private theorem visit_true : visit h r i k a b c d l u e = true := by simp [visit]
end

def src := lem_files% [
  "demo.lem" => "type fan 'a = Stop | Children of ('a -> fan (list 'a))
let stop : fan bool = Stop",
  "branch.lem" => "import Demo
type t 'a 'b ''n = End | Grow of (Demo.fan 'a -> u 'a)
                  | Later of ('b -> t 'a (list 'b) (''n + 1))
and u 'a = Pack of Demo.fan 'a | Back of t 'a bool 3
let echo (x : Demo.fan bool) : u bool = Pack x
let seed : t bool bool 3 = Grow echo
let ready : bool = match seed with | Grow f -> (match f Demo.stop with | Pack _ -> true | _ -> false end) | _ -> false end
let read : bool = match echo Demo.stop with | Pack x -> (match x with | Demo.Stop -> true | _ -> false end) | _ -> false end
assert yes : read
assert no : if read then false else true"]

def groups := src.val.flatMap Source.typeGroups
def first := groups.head?.getD []
def second := groups[1]?.getD []
abbrev U := Profiles.named (arities ["Demo"] first ++ arities ["Branch"] second)
def one := (success (elaborateWith (described U) ["Demo"] .initial first) (by lem_rfl)).val
def two := (success (elaborateWith (described U) ["Branch"] one.remember second) (by lem_rfl)).val
def plan := extend (prepare one .unit) two (next_safe two (prepare_within one .unit))

def target (isa : Bool) := if isa then Surface.Target.isabelle else .hol

noncomputable def linked (isa : Bool) :=
  src.link _ _ (plan.withPatterns (target isa)).hooks (by cases isa <;> lem_rfl)

theorem covered (isa : Bool) :
    ((plan.reader (target isa)).files? (linked isa).development.files rfl rfl).isSome := by
  cases isa <;> lem_rfl

noncomputable def claim (isa yes : Bool) :=
  namedClaim (linked isa).development ["Branch", if yes then "yes" else "no"]
    (by cases isa <;> cases yes <;> lem_rfl)

-- Check the symbolic width on the original Later edge for every n.
private def later (n : Nat) : Option (Core.TypeCtor × List Nat) := do
  let cs ← (templates two.schema.labels).head?
  let ⟨_, _, t⟩ ← (← cs[2]?).head?
  let .arr _ (.named c ws _) := t.erase (fun _ => n) | none
  return (c, List.ofFn ws)

example (n : Nat) : later n = some (⟨["Branch"], "t", 2, 1⟩, [n + 1]) := by lem_rfl

-- The common-profile reader declines this group. Duplicate ownership
-- and a missing import cannot be rescued by a preallocated carrier.
example : (elaborate ["Branch"] one.remember second).toOption.isNone := by lem_rfl
example : (plan.owner? ["Branch", "End"]).isSome := by lem_rfl
example : ({ plan with others := [⟨plan.before, plan.schema, plan.realizes⟩], count := rfl }.owner? ["Branch", "End"]).isNone := by lem_rfl
example (isa : Bool) :
    (Elaboration.linkFilesWith _ _ (plan.withPatterns (target isa)).hooks (src.val.drop 1)).toOption.isNone := by
  cases isa <;> lem_rfl

-- Demo.fan uses its argument in an arrow domain. Importing it does
-- not license recursion underneath that argument.
private def hidden := lem_files% ["bad.lem" => "import Demo
type bad 'a = Leaf | Hide of Demo.fan (bad 'a)"]

example : (elaborateWith (described U) ["Bad"] one.remember
    ((hidden.val.flatMap Source.typeGroups).head?.getD [])).toOption.isNone := by lem_rfl

attribute [local irreducible] plan
private abbrev left := plan.group ⟨1, by decide +kernel⟩
private abbrev i : left.schema.header.Index := ⟨0, by decide +kernel⟩
private abbrev k : plan.schema.header.Index := ⟨1, by decide +kernel⟩
private abbrev stop : left.schema.group.Tag i := ⟨0, by decide +kernel⟩
private abbrev pack : plan.schema.group.Tag k := ⟨0, by decide +kernel⟩
private def a : U.instanceAt left.schema.header i := (Adapter.anchor, fun _ => ⟨Bool, false⟩)
private def b : U.instanceAt plan.schema.header k :=
  (Adapter.anchor, fun _ => ⟨Bool, false⟩)

theorem yes (isa : Bool) : (claim isa true).claim.run = true := by
  refine Eq.trans ?_ (@visit_true U plan.types left.schema plan.schema left.realizes plan.realizes i k a b stop pack ?_ ?_ ?_)
  all_goals cases isa <;> lem_rfl

theorem observed (isa v : Bool) : (claim isa v).claim.run = v := by
  cases v
  · have eq : (claim isa false).claim.run = (if (claim isa true).claim.run then false else true) := by
      cases isa <;> lem_rfl
    rw [eq, yes]; rfl
  · exact yes isa

attribute [local irreducible] linked
open Reconstruction.Whole

/-- Recover both signed observations in the same original history. -/
theorem whole (isa : Bool) :
    let dev := (linked isa).development
    ∃ (x : BatchTree (plan.source (target isa)) (target isa) (linked isa).inputs (Reconstruction.eraseBuild dev))
      (ok : x.Matches (plan.alignment (target isa))),
      ∀ b, ∃ u ∈ goals dev x ok, u.claim = (claim isa b).claim.obligation ∧
        (u.Holds (Development.runtime u.claim.origin) (Prepared.direct dev u) ↔ b = true) := by
  let dev := (linked isa).development
  obtain ⟨x, ok⟩ := (plan.reader (target isa)).covers dev rfl rfl (covered isa)
  refine ⟨x, ok, fun b => ?_⟩
  simpa only [observed] using Prepared.goal_of_claim dev x ok (List.mem_of_find?_eq_some (claim isa b).found)

-- Reuse the ledger proof twice without deciding inclusion by enumeration.
-- Local fields refer to earlier declarations by their unqualified names.
namespace Local

def text := lem_files% ["local.lem" => "type fan 'a = Stop | Children of ('a -> fan (list 'a))
type bag 'a = Bag of fan 'a
type box ''n 'a = Box of bag 'a
let empty : fan bool = Stop
let folded : bag bool = Bag empty
let packed : box 5 bool = Box folded
assert test : match packed with | Box _ -> true | _ -> false end"]
def rows := text.val.flatMap Source.typeGroups
def row (i : Nat) := rows[i]?.getD []
def q := (success (elaborate ["Local"] .initial (row 0)) (by lem_rfl)).val
def r := (success (elaborate ["Local"] q.env (row 1)) (by lem_rfl)).val
def s := (success (elaborate ["Local"] r.env (row 2)) (by lem_rfl)).val
def base := prepare q .unit
theorem safe : protectedBy base ⊆ r.schema.header.old := next_safe r (prepare_within q .unit)
def plan := extend (extend base r safe) s (next_safe s (extend_within base r safe))
noncomputable def linked (isa : Bool) :=
  text.link _ _ (plan.withPatterns (target isa)).hooks (by cases isa <;> lem_rfl)
theorem readFile (isa : Bool) :
    ((plan.reader (target isa)).files? (linked isa).development.files rfl rfl).isSome := by
  cases isa <;> lem_rfl

end Local

run_elab do
  for name in [``Batch.head_eq, ``extend_agrees, ``extend_schemas, ``extend_within, ``realizesAt, ``seed_iff,
      ``Local.readFile, ``Labels.Realizes.ctorFamily_eval, ``Labels.Published.family_eval, ``Labels.exports, ``Prepared.goal_of_claim, ``whole] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on unapproved axiom {ax}"

end Silmaril.Logic.Lem.Datatype.Positive.Branching.Changing.HistoryTests
