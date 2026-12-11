module

import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Datatype.Adapter.Expression.Record
import Silmaril.Logic.Lem.Datatype.Adapter.Standard.Thms
import Silmaril.Logic.Lem.Standard.Thms
meta import Silmaril.Logic.Lem.Standard.Defs

/-! # Positive predicate rules in both Standard prover selections -/

namespace Silmaril.Logic.Lem.Indreln.Source.GuardTests
open Elaboration
open scoped Shallow

-- Only the singleton display constrains ws independently of the projection.
private def parsed := lem_files% ["guard.lem" => "
type wr = <| thread : bool; tag : bool |>
class (Eq 'a) val (=) : 'a -> 'a -> bool end
instance (Eq bool) let (=) x y = if x then y else if y then false else true end
indreln [P : wr -> set bool -> set bool -> bool]
  write : forall w ws. ws = w.thread ==> P w {ws} {}
"]

private theorem ok (t : Surface.Target) (h : t = .hol ∨ t = .isabelle) :
    (Standard.linkFiles t parsed.val (some Standard.fullPredicates)).toOption.isSome = true := by
  rcases h with rfl | rfl <;> lem_rfl

private def site? := parsed.val.head?.bind fun f =>
  f.decls.getLast?.bind fun d => match d.val with
    | .relations ts rs rules => some (ts, rs, rules)
    | _ => none

private def site := site?.get (by lem_rfl)

private theorem active : InSources parsed.val ["Guard"] (.relations site.1 site.2.1 site.2.2) :=
  ⟨_, List.mem_cons_self, "Guard", by lem_rfl, .tail (.tail (.tail .head))⟩

private noncomputable def linked (t) (h : t = Surface.Target.hol ∨ t = .isabelle) :=
  parsed.standardWith t _ (ok t h)

private theorem realized (t) (h : t = Surface.Target.hol ∨ t = .isabelle) :
    Standard.linkSources t _ (some Standard.fullPredicates) = .ok (linked t h) ∧
      Adapter.Realized (linked t h).development.world ["Guard"] site.2.1 site.2.2 ∧
      GuardsOnly site.2.1 site.2.2 :=
  ⟨parsed.standardWith_ok (ok t h), (linked t h).relations active (by rcases h with rfl | rfl <;> lem_rfl),
    ((checkGuardsOnly site.2.1 site.2.2).toOption.get (by lem_rfl)).down⟩

-- The final export uses the selected dictionary, even when its method is
-- deliberately different from structural equality.
private def custom := lem_files% ["custom.lem" => "
class (Eq 'a) val (=) : 'a -> 'a -> bool end
instance (Eq bool) let (=) x y = if x then false else y end
indreln [P : bool -> bool] write : forall x. x = true ==> P x
assert a : P true
assert b : P false
"]

private theorem dictionary (t : Surface.Target) (h : t = .hol ∨ t = .isabelle) :
    (Standard.linkFiles t custom.val).toOption.map (fun d => d.2.claims.map Claim.run) =
      some [false, true] := by
  rcases h with rfl | rfl <;> lem_rfl

-- Recover the existing semantics from the very term stored in a rule.
variable {selection : Surface.Target} {w : World} {ns : Namespace} {blocked : List Key}
  {names ps ls : List String} {plain : Bool} {Γ : Core.Ctx ps.length ls.length} {a : Core.Ty ps.length}
  (p : Standard.Prepared selection) (hr : w.rules = some p.rules) {t : Core.Term w.frag Γ a}

example {xs} (h : ExpressionLinks w ns blocked names ps ls plain Γ (.set xs) t) :
    Sugar.Adapter.Origin p.sugar w ns ps ls Γ (.set xs) a t.erase :=
  Sugar.Adapter.origin_of_governed p.governsSugar h.lowers hr rfl

example {e} (h : ExpressionLinks w ns blocked names ps ls plain Γ e t)
    (sel : Datatype.Adapter.Selection ns ls e) :
    Datatype.Adapter.FieldValue p.groups w ns e t :=
  (Datatype.Adapter.GovernsRecords.standard p).select hr sel h.lowers

private def setup := "
type wr = <| thread : bool; tag : bool |>
val mk : bool -> wr let mk x = <| thread = x; tag = false |>
class (Eq 'a) val (=) : 'a -> 'a -> bool end
instance (Eq bool) let (=) x y = if x then y else if y then false else true end
val hit : set bool -> bool let hit s = exists (x IN s). x
"

private def run (target : Surface.Target) (src : String) : Check (List Bool) :=
  (Standard.linkSources target [("test.lem", setup ++ src)]).map fun d => d.development.claims.map Claim.run

private def mutualRules := "
indreln [P : bool -> bool] and [Q : bool -> bool]
  write : forall x. x = hit {(mk true).thread} ==> P x
  and step : forall x. P (hit {(mk x).thread}) && x = true ==> Q x
assert yes : Q true
assert no : Q false"

#guard [Surface.Target.hol, .isabelle].all fun target =>
  (run target mutualRules).toOption == some [true, false] &&
  (run target (mutualRules.replace "(mk true).thread" "(mk true).tag")).toOption == some [false, false] &&
  (run target (mutualRules.replace "{(mk true).thread}" "{}")).toOption == some [false, false]

#guard [Surface.Target.hol, .isabelle].all fun target =>
  (run target "indreln [P : list bool -> bool] c : forall x. x = true ==> P [(mk x).thread]
    assert yes : P [true]
    assert no : P [false]").toOption == some [true, false]

private def pred := "
indreln [P : wr -> set bool -> set bool -> bool]
  write : forall w ws. ws = w.thread ==> P w {ws} {}"

private def rejects (target : Surface.Target) (src expected : String) : Bool :=
  match run target src with
  | .ok _ => false
  | .error e => e.message.contains expected

#guard [Surface.Target.hol, .isabelle].all fun target =>
  let bad := fun x y => rejects target (pred.replace x y)
  bad "w.thread" "w.absent" "unknown record field" &&
  bad "w.thread" "w" "inconsistent rule types" &&
  bad "forall w ws" "forall w w ws" "duplicate" &&
  bad "forall w ws" "forall w ws P" "shadowing" &&
  bad "forall w ws" "forall w ws extra" "ambiguous quantified" &&
  bad "{ws}" "{ws;w}" "inconsistent rule types" &&
  bad "{ws}" "{P w {} {}}" "forbidden relation" &&
  bad "w.thread" "(P w {} {}).thread" "forbidden relation" &&
  bad "ws =" "P w {} {} =" "forbidden relation" &&
  bad "w.thread" "P w {} {}" "forbidden relation" &&
  bad "ws = w.thread" "P w {}" "argument count" &&
  bad "ws = w.thread" "P w {P w {} {}} {}" "forbidden relation" &&
  bad "{ws}" "{(w, [P w {} {}])}" "forbidden relation" &&
  rejects target (mutualRules.replace "(mk true).thread" "Q true") "forbidden relation" &&
  rejects target "indreln [P : bool -> bool; f : input -> list] c : forall x. x = true ==> P x"
    "reserved rule expression"

-- The checker has no search request. Its ordinary guard must use the
-- actual instance, which accepts false and rejects true on the left.
private def client := lem_files% ["check.lem" => "
class (Eq 'a) val (=) : 'a -> 'a -> bool end
instance (Eq bool) let (=) x y = if x then false else y end
indreln [P : bool -> bool witness type W; check pc;]
  proof : forall x. x = true ==> P x
let answers = [pc (proof_witness true); pc (proof_witness false)]
"]

private def results (t : Surface.Target) : Check (List (Option Bool)) :=
  (Standard.linkFiles t client.val).bind fun ⟨p, d⟩ => do
    let some R := p.results? | reject default "missing result carriers"
    let sig : Core.Scheme := ⟨0, .list (Adapter.maybeTy .bool)⟩
    let some ⟨s, v⟩ := d.world.lookup ["Check", "answers"] | reject default "missing checker client"
    if h : s = sig then
      let vs := d.world.runtimeAt d.files.extension.types_eq sig (h ▸ v) Fin.elim0
      return List.map (R.maybeAt Fin.elim0 .bool).symm vs
    else reject default "wrong answer scheme"

private theorem checked (t : Surface.Target) (h : t = .hol ∨ t = .isabelle) :
    (Standard.linkFiles t client.val).toOption.isSome = true := by
  rcases h with rfl | rfl <;> lem_rfl

#guard [Surface.Target.hol, .isabelle].all fun t =>
  (results t).toOption == some [none, some false] &&
  ["(forall z. P z)", "((fun z -> P z) x)", "(match P x with true -> x | false -> x end)",
   "(match x with true -> x | false -> P x end)"].all fun bad =>
    rejects t ("indreln [P : bool -> bool witness type W; check pc;] c : forall x. " ++
      bad ++ " ==> P x") "forbidden relation"

end Silmaril.Logic.Lem.Indreln.Source.GuardTests
