module

import all Silmaril.Logic.Lem.Sugar.Source.Names
import all Silmaril.Logic.Lem.Shallow.Standard
import all Init.Data.List.Sort.Basic
meta import Silmaril.Logic.Lem.Standard.Defs

/-! # Unsigned constrained bodies with nested quantifiers -/

namespace Silmaril.Logic.Lem.Classes.Adapter.RestrictionTests
open Elaboration

private def lib := "
class (Probe 'a) val good : 'a -> bool end
instance (Probe bool) let good x = x end
"

private def choose := "
open import Lib
let choose rows = if (forall (row MEM rows) (x MEM row). good x) then \"yes\" else \"\"
"

private def client := "
open import Pick String Lib
assert empty : match toCharList (choose ([] : list (list bool))) with [] -> false | _ -> true end
assert hit : match toCharList (choose [[true]]) with [] -> false | _ -> true end
assert miss : match toCharList (choose [[true];[false]]) with [] -> false | _ -> true end
"

private def observed (t : Surface.Target) (body use : String) :=
  (Standard.linkSources t [("lib.lem", lib), ("string.lem", "val toCharList : string -> list char"),
    ("pick.lem", body), ("client.lem", use)]).map fun d =>
    let b := d.development
    let a := Core.Ty.param (0 : Fin 1)
    let expected : Core.Scheme := ⟨1, .arr (.prod (.arr a .bool) .bool)
      (.arr (.list (.list a)) Library.Scalar.string)⟩
    (decide ((b.world.lookup ["Pick", "choose"]).map Sigma.fst = some expected),
      b.claims.map Claim.run)

-- The earlier domain binds the name used in the next domain. The
-- same spelling in an outer scope may be shadowed by the first binder.
private def shadow := choose.replace "rows" "row"

private def invalid := [
  choose.replace "row MEM rows" "row MEM row",
  choose.replace "x MEM row" "x MEM false",
  choose.replace "x MEM row" "row MEM rows",
  choose.replace "good x" "if good x then rows else rows",
  choose.replace "good x" "good absent",
  choose.replace "x MEM row" "x IN row"]

#guard [Surface.Target.hol, .isabelle].all fun t =>
  (observed t choose client).toOption == some (true, [true, true, false]) &&
    (observed t shadow client).toOption == some (true, [true, true, false]) &&
    (observed t (choose.replace "forall" "exists") client).toOption == some (true, [false, true, true]) &&
    !(observed t choose (client.replace "[[true]]" "[[[true]]]")).isOk &&
    invalid.all fun bad => !(observed t bad client).isOk

-- In the first restriction, the domain sees the parameter. Its binder shadows it.
-- A parameter named good hides the class method throughout its scope.
private def direct := "open import Lib
let direct rows = (forall (rows MEM rows) (x MEM rows). good x)
let shadow good rows = exists (row MEM rows). (exists (x MEM row). good x)"

private def directClient := "open import Lib Pick
assert empty : direct ([] : list (list bool))
assert yes : direct [[true]]
assert no : direct [[false]]
assert hidden : shadow (fun (x : bool) -> true) [[false]]
assert miss : shadow (fun (x : bool) -> false) [[true]]"

private def results (t : Surface.Target) (body : String) :=
  (Standard.linkSources t [("use.lem", directClient), ("pick.lem", body), ("lib.lem", lib)]).map fun d =>
    let b := d.development
    let notes := d.prepared.classes.readNotes (w := b.world) b.files.extension.rules_eq
    let table := (inventory notes (publicNames b.exports)).context.qualified
    let needs name := (table.lookup ["Pick", name]).map (·.needs.length)
    (b.claims.map Claim.run, needs "direct", needs "shadow")

#guard [Surface.Target.hol, .isabelle].all fun t =>
  (results t direct).toOption == some ([true, true, false, true, false], some 1, some 0) &&
  !(results t (direct.replace "rows MEM rows" "rows MEM x")).isOk &&
  !(results t (direct.replace "x MEM rows" "x MEM false")).isOk &&
  !(results t (direct.replace "x MEM rows" "rows MEM rows")).isOk

-- Both dictionaries have the same Core type. Exchanging them reverses
-- the two outcomes. The unsigned and signed definitions use opposite
-- orders, even though they have identical source bodies.
private def two := "
class (Z 'a) val pos : 'a -> bool end
instance (Z bool) let pos x = x end
class (A 'a) val neg : 'a -> bool end
instance (A bool) let neg x = if x then false else true end
"

private def ordered (t : Surface.Target) (spec : String) :=
  let body := "open import Two " ++ spec ++ "
    let test xs = if (forall (x MEM xs). pos x) then (exists (x MEM xs). neg x) else true"
  let use := "open import Test Two assert yes : test [true] assert no : test [false]"
  (Standard.linkSources t [("two.lem", two), ("test.lem", body), ("use.lem", use)]).map fun d =>
    let b := d.development
    let notes := d.prepared.classes.readNotes (w := b.world) b.files.extension.rules_eq
    let info := inventory notes (publicNames b.exports)
    let q := info.context.qualified.lookup ["Test", "test"]
    (q.map (fun t => t.needs.map (·.cls.path)), b.claims.map Claim.run)

private def signed := "val test : forall 'a. Z 'a, A 'a => list 'a -> bool"

#guard [Surface.Target.hol, .isabelle].all fun t =>
  let keys := [["Two", "A"], ["Two", "Z"]]
  (ordered t "").toOption == some (some keys, [false, true]) &&
    (ordered t signed).toOption == some (some keys.reverse, [false, true])

-- Bare quantifiers still go to the ordinary binder checker.
example (ns : Namespace) (s : Surface.Span) (all : Bool) (bs : List (Surface.Binder Surface.Expr))
    (body : Surface.Expr) (fuel : Nat) :
    implicitUse ns fuel ⟨s, .quant all bs body⟩ = none := by cases fuel <;> rfl

-- An inference constraint cannot implement a quantifier in the runtime.
open scoped Silmaril.Logic.Lem.Shallow

private def sets := lem_files% ["probe.lem" =>
  "class (Probe 'a) val good : 'a -> bool end
   let result xs = if (forall (x IN xs). good x) then true else false"]

example (t : Surface.Target) (ok : t = .hol ∨ t = .isabelle)
    (q : (D : Core.TypeModel) → Standard.Predicates D) :
    (Standard.linkFiles t sets.val (some q)).toOption.isSome ∧
    (Standard.linkFiles t sets.val).toOption.isNone := by
  rcases ok with rfl | rfl <;> constructor <;> lem_rfl

-- The pair shadows the parameter only inside the guard and projection.
-- Its first component supplies the Probe dictionary. Return the second.
private def pairs := lem_files% ["probe.lem" =>
  "class (Probe 'a) val good : 'a -> bool end
   let pick rows = { y | forall ((rows,y) IN rows) | good rows }"]

private def inspect {t : Surface.Target} {inputs} (p : Standard.Prepared t)
    (linked : Elaboration.DevelopmentWith p.rules p.types inputs) : Bool :=
  let notes := p.classes.readNotes (w := linked.world) linked.files.extension.rules_eq
  let key := ["Probe", "pick"]
  let q := (inventory notes (publicNames linked.exports)).context.qualified.lookup key
  let a := Core.Ty.param (0 : Fin 2)
  let b := Core.Ty.param (1 : Fin 2)
  q.any fun v =>
    decide (v.plain = ⟨2, .arr (Sugar.Sets.ty (.prod a b)) (Sugar.Sets.ty b)⟩) &&
    v.needs.map (fun r => (r.cls.path, r.param.val)) == [(["Probe", "Probe"], 0)]

example (t : Surface.Target) (ok : t = .hol ∨ t = .isabelle)
    (q : (D : Core.TypeModel) → Standard.Predicates D) :
    ((Standard.linkFiles t pairs.val (some q)).map fun b => inspect b.1 b.2) = .ok true ∧
    (Standard.linkFiles t pairs.val).toOption.isNone := by
  rcases ok with rfl | rfl <;> constructor <;> lem_rfl

private def badPair := lem_files% ["probe.lem" =>
  "class (Probe 'a) val good : 'a -> bool end
   let pick rows = { x | forall ((x,x) IN rows) | good x }"]

private def badPredicate := lem_files% ["probe.lem" =>
  "class (Probe 'a) val good : 'a -> bool end
   let pick rows = { y | forall ((x,y) IN rows) | (good x, y) }"]

example (t : Surface.Target) (ok : t = .hol ∨ t = .isabelle)
    (q : (D : Core.TypeModel) → Standard.Predicates D) :
    (Standard.linkFiles t badPair.val (some q)).toOption.isNone ∧
    (Standard.linkFiles t badPredicate.val (some q)).toOption.isNone := by
  rcases ok with rfl | rfl <;> constructor <;> lem_rfl

-- The second domain is the first component of the preceding pair.
-- It may shadow the parameter but cannot bind a name twice.
private def dependent := lem_files% ["probe.lem" =>
  "class (Probe 'a) val good : 'a -> bool end
   let nested rows = { (x,z) | forall ((rows,x) IN rows) ((y,z) IN rows) | good y }"]

private def repeated := lem_files% ["probe.lem" =>
  "class (Probe 'a) val good : 'a -> bool end
   let nested rows = { (x,z) | forall ((rows,x) IN rows) ((x,z) IN rows) | good x }"]

private def forward := lem_files% ["probe.lem" =>
  "class (Probe 'a) val good : 'a -> bool end
   let nested rows = { (x,z) | forall ((p,x) IN y) ((y,z) IN rows) | good p }"]

private def nestedSig : Core.Scheme :=
  let a := Core.Ty.param (0 : Fin 3)
  let b := Core.Ty.param (1 : Fin 3)
  let c := Core.Ty.param (2 : Fin 3)
  let s := Sugar.Sets.ty (.prod (Sugar.Sets.ty (.prod a b)) c)
  ⟨3, .arr (.prod (.arr a .bool) .bool) (.arr s (Sugar.Sets.ty (.prod c b)))⟩

example (t : Surface.Target) (ok : t = .hol ∨ t = .isabelle)
    (q : (D : Core.TypeModel) → Standard.Predicates D) :
    ((Standard.linkFiles t dependent.val (some q)).map fun b =>
        (b.2.world.lookup ["Probe", "nested"]).map Sigma.fst) = .ok (some nestedSig) ∧
    (Standard.linkFiles t repeated.val (some q)).toOption.isNone ∧
    (Standard.linkFiles t forward.val (some q)).toOption.isNone := by
  rcases ok with rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> lem_rfl

-- The anonymous image result is the only constrained occurrence.
-- The wildcard forces the structured route and keeps its independent type.
private def withWildcard := lem_files% ["basic_classes.lem" =>
  "class (SetType 'a) val {ocaml} compareItem : 'a -> 'a -> bool end
   let seconds (_,r) = { y | forall ((x,y) IN r) | true }"]

private def inspectWildcard {t : Surface.Target} {inputs} (p : Standard.Prepared t)
    (linked : Elaboration.DevelopmentWith p.rules p.types inputs) : Bool :=
  let notes := p.classes.readNotes (w := linked.world) linked.files.extension.rules_eq
  let k := ["Basic_classes","seconds"]
  let q := (inventory notes (publicNames linked.exports)).context.qualified.lookup k
  let rel := Sugar.Sets.ty (.prod (.param (1 : Fin 3)) (.param 2))
  q.any fun v =>
    decide (v.plain = ⟨3, .arr (.prod (.param 0) rel) (Sugar.Sets.ty (.param 2))⟩) &&
      v.needs.map (fun r => (r.cls.path, r.param.val)) == [(["Basic_classes","SetType"], 2)]

example (t : Surface.Target) (ok : t = .hol ∨ t = .isabelle)
    (q : (D : Core.TypeModel) → Standard.Predicates D) :
    ((Standard.linkFiles t withWildcard.val (some q)).map fun b => inspectWildcard b.1 b.2) = .ok true := by
  rcases ok with rfl | rfl <;> lem_rfl

-- The empty display in Coq_exps_test.aa is polymorphic. Even without
-- an element occurrence, its result needs the imported SetType class.
private def emptyDisplay := lem_files% [
  "basic_classes.lem" =>
    "class (SetType 'a) val {ocaml} compareItem : 'a -> 'a -> bool end",
  "coq_exps_test.lem" => "open import Basic_classes let aa = { }"]

private def inspectEmpty {t : Surface.Target} {inputs} (p : Standard.Prepared t)
    (b : Elaboration.DevelopmentWith p.rules p.types inputs) : Bool :=
  let notes := p.classes.readNotes (w := b.world) b.files.extension.rules_eq
  let key := ["Coq_exps_test", "aa"]
  let profile := (inventory notes (publicNames b.exports)).context.qualified.lookup key
  let ty := Sugar.Sets.ty (Core.Ty.param (0 : Fin 1))
  profile.any fun v =>
    decide (v.plain = ⟨1, ty⟩) && v.needs.map (fun r => (r.cls.path, r.param.val)) == [(setTypeKey, 0)] &&
      (Shallow.value? b key ⟨1, .arr .bool ty⟩).isSome

example (t : Surface.Target) (ok : t = .hol ∨ t = .isabelle)
    (q : (D : Core.TypeModel) → Standard.Predicates D) :
    ((Standard.linkFiles t emptyDisplay.val (some q)).map fun b => inspectEmpty b.1 b.2) = .ok true := by
  rcases ok with rfl | rfl <;> lem_rfl

-- A fresh name and a pair share one dependent generator sequence.
private def mixedRows := lem_files% ["probe.lem" =>
  "class (Probe 'a) val good : 'a -> bool end
   let nested rows = { y | forall (rows IN rows) ((x,y) IN rows) | good x }"]

private def mixedSig : Core.Scheme :=
  let a := Core.Ty.param (0 : Fin 2)
  let b := Core.Ty.param (1 : Fin 2)
  ⟨2, .arr (.prod (.arr a .bool) .bool)
    (.arr (Sugar.Sets.ty (Sugar.Sets.ty (.prod a b))) (Sugar.Sets.ty b))⟩

private def badRows := lem_files% ["probe.lem" =>
  "class (Probe 'a) val good : 'a -> bool end
   let nested rows = { y | forall (x IN rows) ((x,y) IN x) | good x }"]

example (t : Surface.Target) (ok : t = .hol ∨ t = .isabelle)
    (q : (D : Core.TypeModel) → Standard.Predicates D) :
    ((Standard.linkFiles t mixedRows.val (some q)).map fun b =>
        (b.2.world.lookup ["Probe", "nested"]).map Sigma.fst) = .ok (some mixedSig) ∧
    (Standard.linkFiles t badRows.val (some q)).toOption.isNone := by
  rcases ok with rfl | rfl <;> constructor <;> lem_rfl

-- An implicit name already in scope stays free. A written unrestricted
-- binder shadows it. The nested MEM consumes the preceding set element
-- and only the projected component needs a dictionary.
private def imageScopes := lem_files% ["basic_classes.lem" =>
  "class (SetType 'a) val {ocaml} cmp : 'a -> bool end
   let captured x = { x | true }
   let shadowed x = { x | forall x | true }
   let nested rows = { y | forall (rows IN rows) ((x,y) MEM rows) | true }"]

private def inspectScopes {t : Surface.Target} {inputs} (p : Standard.Prepared t)
    (b : Elaboration.DevelopmentWith p.rules p.types inputs) : Bool :=
  let notes := p.classes.readNotes (w := b.world) b.files.extension.rules_eq
  let table := (inventory notes (publicNames b.exports)).context.qualified
  let check := fun key (s : Core.Scheme) (slot : Nat) =>
    (table.lookup ["Basic_classes",key]).any fun q =>
      decide (q.plain = s) && q.needs.map (fun r => (r.cls.path, r.param.val)) == [(setTypeKey, slot)]
  let rows := Sugar.Sets.ty (.list (.prod (.param (0 : Fin 2)) (.param 1)))
  check "captured" ⟨1, .arr (.param 0) (Sugar.Sets.ty (.param 0))⟩ 0 &&
    check "shadowed" ⟨2, .arr (.param 0) (Sugar.Sets.ty (.param 1))⟩ 1 &&
    check "nested" ⟨2, .arr rows (Sugar.Sets.ty (.param 1))⟩ 1

private def inGuard := lem_files% ["basic_classes.lem" =>
  "class (SetType 'a) val {ocaml} cmp : 'a -> bool end
   let bad = { x | unknown }"]

private def repeatMixed := lem_files% ["basic_classes.lem" =>
  "class (SetType 'a) val {ocaml} cmp : 'a -> bool end
   let bad rows = { x | forall x (x MEM rows) | true }"]

private def wrongDomain := lem_files% ["basic_classes.lem" =>
  "class (SetType 'a) val {ocaml} cmp : 'a -> bool end
   let bad rows = { x | forall (x IN rows) (y MEM rows) | true }"]

example (t : Surface.Target) (ok : t = .hol ∨ t = .isabelle)
    (q : (D : Core.TypeModel) → Standard.Predicates D) :
    ((Standard.linkFiles t imageScopes.val (some q)).map fun b => inspectScopes b.1 b.2) = .ok true ∧
    (Standard.linkFiles t inGuard.val (some q)).toOption.isNone ∧
    (Standard.linkFiles t repeatMixed.val (some q)).toOption.isNone ∧
    (Standard.linkFiles t wrongDomain.val (some q)).toOption.isNone := by
  rcases ok with rfl | rfl <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> lem_rfl

-- The callback shadows x only in the predicate. The argument uses
-- the original x. Swapping the two fields changes the observation.
private def callback (t : Surface.Target) (expr : String) :=
  let src := "class (Probe 'a) val good : 'a -> bool end
    instance (Probe bool) let good x = x end
    let apply f a = f a
    let test x = " ++ expr ++ "
    assert yes : test true
    assert no : test false"
  (Standard.linkSources t [("probe.lem", src)]).toOption.map fun b => b.development.claims.map Claim.run

#guard [Surface.Target.hol, .isabelle].all fun t =>
  callback t "apply (fun (x,y) -> good y) (false,x)" == some [true, false] &&
  (callback t "apply (fun (x,x) -> good x) (false,x)").isNone &&
  (callback t "apply (fun (x,y) -> good y) (y,x)").isNone &&
  (callback t "apply (fun (x,y) -> good y) (true,false,x)").isNone

-- Both active methods have the same type. Unsigned collection aliases
-- must *apply* the signed function in its original dictionary order.
private def orderProbe := lem_files% ["basic_classes.lem" =>
  "class (SetType 'a) val keep : 'a -> bool end
   class (Eq 'a) val equal : 'a -> bool end
   val signed : forall 'a. SetType 'a, Eq 'a => 'a -> bool * bool
   let signed x = (keep x, equal x)
   let copied = signed"]

section
variable (t : Surface.Target) (ok : t = .hol ∨ t = .isabelle)
private noncomputable def tested := orderProbe.standard t (by rcases ok with rfl | rfl <;> lem_rfl)
private def sig : Core.Scheme :=
  let a := Core.Ty.param (0 : Fin 1)
  let dict := (a.arr .bool).prod .bool
  ⟨1, dict.arr (dict.arr (a.arr (.prod .bool .bool)))⟩

private noncomputable def copied :=
  (Shallow.value? (tested t ok).development ["Basic_classes", "copied"] sig).get
    (by rcases ok with rfl | rfl <;> lem_rfl)
private noncomputable def signedRef :=
  (Shallow.value? (tested t ok).development ["Basic_classes", "signed"] sig).get
    (by rcases ok with rfl | rfl <;> lem_rfl)

example (δ : Core.TyEnv 1) (a b : ((δ 0).carrier → Bool) × Bool) (x : (δ 0).carrier) :
    (copied t ok).apply δ a b x = (b.1 x, a.1 x) ∧
    (signedRef t ok).apply δ a b x = (a.1 x, b.1 x) := by
  rcases ok with rfl | rfl <;> constructor <;> lem_rfl
end

end Silmaril.Logic.Lem.Classes.Adapter.RestrictionTests
