module

public import Silmaril.Logic.Lem.Elaboration.Defs
import Silmaril.Logic.Lem.Directives.Linker.Hooks
meta import Silmaril.Logic.Lem.Elaboration.Defs
meta import Silmaril.Logic.Lem.Directives.Linker.Hooks

/-! # Scoped type-only declarations through the ordinary source linker -/

namespace Silmaril.Logic.Lem.Elaboration.Unavailable.Tests
open Core

private def run (ss : Sources) (t := Surface.Target.hol) :=
  linkSourcesWith (rules t) TypeModel.unit (adapter t _).hooks ss

private def original := "module M = struct
  val (++) [`add`] : forall 'a. 'a -> 'a -> bool
  declare ascii_rep function add = `alsoAdd`
  let {isabelle} (++) a b = true
  declare hol target_rep function alsoAdd =
end"

private def imports : Sources :=
  [("b.lem", "import A
    module N = A.M
    declare ascii_rep function N.add = `third`"), ("a.lem", original)]

private def throughImports : Bool := Id.run do
  let .ok d := run imports | return false
  let b := d.development
  let k := ["A", "M", "++"]
  let ns := publicNames b.exports
  let sig : Signature := ⟨["a"], .arr (.param 0) (.arr (.param 0) .bool)⟩
  let some m := b.exports.lookup "B" | return false
  return b.world.vacant k && b.separated && decide (ns.unavailableAt k = some sig) &&
    decide (m.exports.unavailable k = some sig.scheme) &&
    [["A","M","++"], ["A","M","add"], ["B","N","alsoAdd"], ["B","third"]].all
      (fun path => ((ns.resolve default path).toOption.map Subtype.val) == some k)

#guard throughImports

-- Every installation sees the actual input file and the full lexical
-- block. Inactive declarations advance once. Leaving a child resumes
-- the parent, even when a continuation adds a second module alias.
private def positions (jobs : List Job) : List (Option String × Key × Nat × Nat × Bool) :=
  jobs.filterMap fun j => match j with
    | .install s d _ => some (s.sourceFile.map (·.filename), s.path, s.block.length,
        s.remaining.length, s.remaining.head?.any (fun x => x.span == d.span))
    | _ => none

private def cursor : Bool := Id.run do
  let .ok a := run [("a.lem", original ++ " declare ascii_rep function M.add = `inParent`")]
    | return false
  let .ok bs := parseSources (imports.take 1)
    | return false
  let .ok b := linkAfter (adapter .hol _).hooks a.development bs | return false
  return positions b.files.jobs == [
    (some "a.lem", ["A","M"], 4, 4, true),
    (some "a.lem", ["A","M"], 4, 3, true),
    (some "a.lem", ["A","M"], 4, 1, true),
    (some "a.lem", ["A"], 2, 1, true),
    (some "b.lem", ["B"], 3, 1, true)]

#guard cursor

-- Identical alias nodes with identical spans still have different tails.
private def duplicateSite : Bool := Id.run do
  let .ok a := run [("a.lem", original)] | return false
  let .ok [f] := parseSources (imports.take 1) | return false
  let some last := f.decls.getLast? | return false
  let .ok b := linkAfter (adapter .hol _).hooks a.development [{f with decls := f.decls ++ [last]}]
    | return false
  return (positions b.files.jobs).drop 3 == [
    (some "b.lem", ["B"], 4, 2, true), (some "b.lem", ["B"], 4, 1, true)]

#guard duplicateSite

private def fails (ss : Sources) (message : String) : Bool :=
  match run ss with
  | .ok _ => false
  | .error d => d.message.contains message

private def bad (src message : String) := fails [("bad.lem", src)] message

private def noValue := "val f [`alt`] : bool declare hol target_rep function alt = ;;"

#guard fails (imports ++ [("c.lem", "open import B assert c : third true true")]) "unavailable"
#guard fails (imports ++ [("c.lem", "assert c : B.third true true")]) "unbound module"
#guard bad "val f : bool assert early : f declare hol target_rep function f =" "unavailable"
#guard bad "assert early : f val f : bool declare hol target_rep function f =" "unbound"
#guard bad "declare hol target_rep function f = ;; val f : bool" "preceding"
#guard bad "let f = true declare hol target_rep function f =" "preceding"
#guard bad (noValue ++ "declare hol target_rep function f =") "preceding"
#guard bad (noValue ++ "let f = true") "duplicate"
#guard (run [("s.lem", noValue ++ "declare ascii_rep function f = `alt`")]).isOk
#guard bad (noValue ++ "val g : bool declare hol target_rep function g = ;;
    declare ascii_rep function g = `alt`") "publication"
#guard bad (noValue ++ "assert c : alt") "unavailable"
#guard bad "val f : bool declare hol target_rep function f x =" "formals"
#guard bad "val f : bool -> bool -> bool declare hol target_rep function f x x =" "formals"
#guard bad "val f : bool declare isabelle target_rep function f =" "no active"
#guard bad "val f : bool" "no active"
#guard bad "val f : absent declare hol target_rep function f =" "unknown type"
#guard bad "val f : bool module N = struct declare hol target_rep function f = end" "preceding"

private def chosen := "val f [`same`] : bool
    let {isabelle} f = true
    declare hol target_rep function same = ;;
    assert {isabelle} p : same"

#guard ((run [("s.lem", chosen)] .isabelle).toOption.map fun d =>
  d.development.claims.map Claim.run) == some [true]
#guard (run [("s.lem", chosen)]).isOk
#guard (run [("s.lem", chosen.replace "{isabelle} f" "{isabelle} same")]).isOk

-- An inactive plain binding at a second forward spelling must leave
-- the local promise for the selected branch. Both imports use one key.
private def split (t : Surface.Target) (v : Bool) : Bool := Id.run do
  let h := ((adapter t TypeModel.unit).combine (Directives.Linker.adapter t _) rfl).hooks
  let ss : Sources := [("use.lem", "import Base module K = Base.M
      assert one : K.add true false assert two : K.keep true false"),
    ("base.lem", "module M = struct
      val (++) [`add`] : bool -> bool -> bool
      declare ascii_rep function add = `keep`
      let {isabelle} keep a b = b
      let {hol} (++) a b = a
    end")]
  let .ok d := linkSourcesWith _ _ h ss | return false
  let b := d.development
  let k := ["Base", "M", "++"]
  return b.claims.map Claim.run == [v, v] && (b.world.lookup k).isSome &&
    ((publicNames b.exports).unavailableAt k).isNone &&
    ["add", "keep"].all (fun x => b.world.vacant ["Base", "M", x])

#guard split .hol true
#guard split .isabelle false
#guard bad "val f [`alt`] : bool let {isabelle} alt = true" "no active"
#guard bad "val f [`alt`] : bool let {isabelle} alt = true assert p : alt
  let {hol} f = true" "no preceding"
#guard bad "val f [`alt`] : bool module N = struct let alt = true end
  open N let {isabelle} alt = false let {hol} f = true" "ASCII alias"

-- Local shadowing cannot alter the imported key. A local value prefix
-- can hide a module from expressions but not from a directive.
private def shadow : Sources :=
  [("a.lem", noValue), ("b.lem", "open import A let f = true let A = false
    declare ascii_rep function A.alt = `other`
    assert p : f assert q : let other = true in other")]

#guard ((run shadow).toOption.map fun d => d.development.claims.map Claim.run) == some [true, true]
#guard fails (shadow ++ [("x.lem", "open import B assert bad : other")]) "unavailable"

-- A separate policy recognizes one absent bool specification. The
-- common source check must reject a forged type or a dropped spelling.
private def missing : Publication := specPub "f" none ⟨[], .bool⟩

private def absent : Rules where
  target := .hol
  declaration w _ d p v := (d.val matches .spec ..) ∧ p = missing ∧ v = w

private def absentHook : Adapter absent TypeModel.unit := fun _ i => {
  plan _ _ d := if d.val matches .spec .. then some (.ok missing) else none
  install w hr _ _ d p _ :=
    if h : (d.val matches .spec ..) ∧ p = missing then
      some (.ok ⟨w, .id w, _, hr, i.rules.2.2.1 _ _ _ _ _ ⟨h.1, h.2, rfl⟩⟩)
    else none}

private def missingOK (txt : String) : Bool :=
  (linkSourcesWith _ _ absentHook.hooks [("x.lem", txt)]).isOk

#guard missingOK "val f : bool"
#guard !missingOK "val f [`alias`] : bool"
#guard !missingOK "val f : nat"
#guard !missingOK "val other : bool"

-- An adversarial installer really does add a hidden implementation
-- under another file's key. It cannot pass the final registry check.
private def forged : Rules where
  target := .hol
  declaration _ _ _ _ v := (v.lookup ["A", "f"]).isSome

private def injector : Adapter forged TypeModel.unit := fun _ i => {
  plan _ _ d := if d.val matches .value .. then some (.ok {}) else none
  install w hr _ _ _ _ _ :=
    if fresh : w.lookup ["A", "f"] = none then
      let e := Extension.add w ["A", "f"] ⟨0, .bool⟩ (.bool true) fresh
      some (.ok ⟨_, e, _, hr, i.rules.2.2.1 _ _ _ _ _ rfl⟩)
    else none}

private def hidden : Bool := Id.run do
  let h := ((adapter .hol TypeModel.unit).combine injector rfl).hooks
  let .ok start := linkSourcesWith _ _ h [("a.lem", noValue)] | return false
  let .ok more := parseSources [("unrelated.lem", "let private = true")] | return false
  let .error e := linkAfter h start.development more | return false
  return e.message.contains "runtime implementation"

#guard hidden

end Silmaril.Logic.Lem.Elaboration.Unavailable.Tests
