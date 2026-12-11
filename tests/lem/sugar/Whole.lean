module

import Silmaril.Logic.Lem.Sugar.Standard.Defs
meta import Silmaril.Logic.Lem.Sugar.Standard.Defs
import tests.lem.standard.Supplements
meta import tests.lem.standard.Supplements
import Silmaril.Logic.Lem.Shallow.Defs
meta import Silmaril.Logic.Lem.Shallow.Defs
import tests.lem.sugar.Reading
meta import tests.lem.sugar.Reading
import Lean.Data.Json

/-! # Pinned do and collection clients with the original imports

Install mathematical supplies without calling them. Evaluate only
the Maybe probes and list-based queries. Read the original RHSs
against the complete saved terms and resolve the public exports.
-/

open Silmaril.Logic.Lem Core Elaboration Library.Lists
open Lean (Json toJson)

open Tests.Supplements (outside arb guarded)

-- Opt in to a total case model at every carrier. This value has no
-- source name. The strict check must still refuse test5.
private def uncovered := Silmaril.Logic.HOL.Pointed.point

private def client : String := "open import Pervasives_extra Do_notation
  val extract : maybe nat -> list nat
  let extract x = match x with Nothing -> [] | Just y -> [y] end
  val triple : maybe (nat * nat * nat) -> list nat
  let triple x = match x with Nothing -> [] | Just (a,b,c) -> [a;b;c] end
  val bump : nat -> maybe nat
  let bump x = Just (x + 1)
  val small : nat -> maybe nat
  let small x = if x < 4 then Just x else Nothing
  let samples = [extract test1; extract test2; extract test3; extract test4; triple test5;
    extract (test6 M.return 3); extract (test6 bump 3); extract (test6 small 4); extract (test6 small 3)]"

open Indreln.Source.Adapter (maybeTy)

private def expected : List Scheme :=
  let simple : Scheme := ⟨0, maybeTy .nat⟩
  let poly : Scheme := ⟨1, maybeTy (.param 0)⟩
  let fn := Ty.arr .nat (maybeTy .nat)
  [simple, poly, poly, simple, ⟨0,maybeTy (.prod .nat (.prod .nat .nat))⟩,⟨0,.arr fn fn⟩]

private def mono (a : Ty 0) : Scheme := ⟨0, a⟩
private def pair : Ty 2 := .prod (.param 0) (.param 1)
private abbrev emptySet := Library.Collections.Op.empty.profile.lower
private def tests (s : Scheme) (ids : List Nat) := ids.map fun i => ("test" ++ toString i, s)

-- Use the original nodes, offsets and module names, including the
-- parameter hidden by the Boolean result of test58.
private def basic :=
  tests ⟨1,.list (.param 0)⟩ [35] ++ tests (mono (.list .nat)) [36,37,38,39,43] ++
  tests ⟨1, Sugar.Sets.ty (.param 0)⟩ [48,49] ++ tests emptySet [53] ++ tests ⟨2, Sugar.Sets.ty pair⟩ [50] ++
  tests ⟨2,.arr (Sugar.Sets.ty (.param 0)) (.arr (.list (.param 1)) (Sugar.Sets.ty pair))⟩ [51] ++
  tests (mono (Sugar.Sets.ty .nat)) [52,54,55,56,66] ++ tests (mono .bool) [57,59,60,61] ++
  tests ⟨1, .bool⟩ [58] ++
  tests ⟨3,.arr (.param 0) (.arr (.list (.prod (.param 1) (.param 2))) (.list (.param 2)))⟩ [62]

private def exps :=
  tests (mono (.list .nat)) [8,9] ++
  tests (mono (.list (.named ⟨["Exps"],"t",0,0⟩ Fin.elim0 Fin.elim0))) [10] ++
  tests (mono (Sugar.Sets.ty .nat)) [23,24,25,26,27,28,32,33,42,43,44,45,59] ++
  tests (mono (Sugar.Sets.ty (.prod (Sugar.Sets.ty .nat) .nat))) [30] ++
  tests (mono (.list .nat)) [29,52,53,54,55,56,57,58] ++
  tests (mono (.list (.prod (.list .nat) .nat))) [31] ++
  tests (mono .bool) [34,35,36,37,38,39,40,41,46,47,48,49,60,78,79,80] ++
  tests (mono (.arr (.list (.list .nat)) .bool)) [71] ++ tests emptySet [82,83,84]

private def cross (args : Ty 2) : Scheme := ⟨2, .arr (.arr pair args) (.arr (.list pair) .bool)⟩

private def pats :=
  tests (mono .bool) [47,48,49] ++
  tests (cross (.arr (.param 0) (.arr (.param 1) .bool))) [54] ++
  tests (cross (.arr (.param 0) .bool)) [55]

private def slices : List (String × List (Nat × Nat) × List (String × Scheme)) :=
  [("Basic_exprs", [(5,5),(66,70),(78,78),(86,103),(106,106)], basic),
   ("Exps", [(6,8),(34,36),(55,98),(116,118)], exps),
   ("Pats3", [(164,164),(240,249),(252,252),(268,269)], pats),
   ("Warn", [(10,11)], tests (mono .bool) [0]),
   ("Holtest", [(49,49)], tests (mono (Sugar.Sets.ty .bool)) [12]),
   ("Typing_problems", [(6,12)], [("test",mono .bool)])]

-- The original Sets has eight bodyless signatures and an ambiguous
-- numeral instance. Give only its two data sources natural types.
private def setNames :=
  let s := Sugar.Sets.ty (n := 0) .nat
  [("s1",emptySet), ("inc2_set",mono (.arr .nat s))] ++
    ["s2","s6","s7","s9b"].map (fun k => (k,mono s)) ++
    ["s8","s9a"].map (fun k => (k,mono (Sugar.Sets.ty (.prod .nat .nat))))

private def signed : List (String × List (Nat × Nat) × String × List (String × Scheme)) :=
  [("Typing_problems", [(20,22)], "val pred3 : nat * nat -> bool val pred4 : nat * nat -> bool",
     [("test2", mono .bool)]),
   ("Sets", [(4,7),(17,27)], "val s2 : set nat val inc2_set : nat -> set nat", setNames),
   ("Holtest", [(51,51)], "val test13 : forall 'a. Eq 'a => 'a -> bool",
     tests ⟨1, .arr (Library.Collections.eqType.dict (.param 0)) (.arr (.param 0) .bool)⟩ [13])]

private def focus (f : Surface.File) (spans : List (Nat × Nat)) : Surface.File :=
  let inside := fun (d : Surface.Decl) =>
    let line := d.span.start.line
    line == 1 || spans.any fun (lo, hi) => lo ≤ line && line ≤ hi
  {f with decls := f.decls.filter inside}

private def verify {r D fs} (d : DevelopmentWith r D fs) (owner : String)
    (keys : List (String × Scheme)) : Check Unit := do
  for (k,s) in keys do
    let path := [owner,k]
    let some v := Shallow.value? d path s | reject default ("missing or mistyped " ++ owner ++ "." ++ k)
    unless v.key == path do reject default ("shadowed " ++ k)

-- No full quantifier or set operation occurs in these computations.
private def lists {r D fs} (d : DevelopmentWith r D fs) : Check Json := do
  let read : Nat → (a : Ty 0) → Check (@Val 0 D Fin.elim0 a) := fun i a => do
    let k := "test" ++ toString i
    let some v := Shallow.value? d ["Exps", k] (mono a) | reject default ("missing Exps." ++ k)
    return v.apply Fin.elim0
  let front : List Nat ← read 8 (.list .nat)
  let front' : List Nat ← read 9 (.list .nat)
  unless front == [1,2,3,4,5] && front' == front do reject default "wrong Exps cons results"
  let xs : List Nat ← read 29 (.list .nat)
  let ys : List (List Nat × Nat) ← read 31 (.list (.prod (.list .nat) .nat))
  let allRows : List (List Nat) → Bool ← read 71 (.arr (.list (.list .nat)) .bool)
  let answers := [[], [[1,2],[],[4]], [[1],[5]]].map allRows
  unless xs == [2,3,3,4,4,5] && ys == [([1,2],1),([1,2],2),([3,4],3),([3,4],4)] &&
      answers == [true,true,false] do reject default "wrong Exps list results"
  let mut rows := [("test8", toJson front), ("test9", toJson front'), ("test29", toJson xs),
    ("test31", toJson ys), ("test71", toJson answers)]
  -- Tuple and constructor patterns select one row each. The remaining
  -- ranges are empty or contain no match for their list pattern.
  for i in [52,53,54,55,56,57,58] do
    let k := "test" ++ toString i
    let zs : List Nat ← read i (.list .nat)
    unless zs == (if i ≤ 53 then [1] else []) do reject default ("wrong Exps." ++ k)
    rows := (k, toJson zs) :: rows
  for i in [37,39,60] do
    let k := "test" ++ toString i
    let all : Bool ← read i .bool
    unless all == (i == 60) do reject default ("wrong Exps." ++ k)
    rows := (k, toJson all) :: rows
  return Json.mkObj rows

-- Only the off-diagonal pairs distinguish the two nested restrictions
-- from a zip. Both checks also quantify over an empty list.
private def crossProducts {r D fs} (d : DevelopmentWith r D fs) : Check Json := do
  let some closed := Shallow.value? d ["Pats3", "test54"] (cross (.arr (.param 0) (.arr (.param 1) .bool)))
    | reject default "missing Pats3.test54"
  let some first := Shallow.value? d ["Pats3", "test55"] (cross (.arr (.param 0) .bool))
    | reject default "missing Pats3.test55"
  let δ : TyEnv 2 := fun _ => ⟨Bool,false⟩
  let both : (Bool × Bool → Bool → Bool → Bool) → List (Bool × Bool) → Bool := closed.apply δ
  let one : (Bool × Bool → Bool → Bool) → List (Bool × Bool) → Bool := first.apply δ
  let inputs := [[], [(true,false)], [(true,false),(true,true)], [(true,false),(false,true)]]
  let left := inputs.map (both fun y a b => y == (a,b))
  let right := inputs.map (one fun y a => y.1 == a)
  unless left == [true,true,false,false] && right == [true,true,true,false] do
    reject default "wrong Pats3 quantifier results"
  return Json.mkObj [("test54", toJson left), ("test55", toJson right)]

-- Keep the full declaration order and scope except for two refutable
-- patterns outside the collection section. Record both omissions.
private def expsSubset {r D fs} (h : Hooks (some r) D) (base : DevelopmentWith r D fs)
    (f : Surface.File) : Check Json := do
  let omitted := ["test67a", "test81"]
  let name := fun (d : Surface.Decl) =>
    match d.val with
    | .value (.plain _ binding) => (bindingRhs binding).map (·.1.val)
    | _ => none
  let (removed, kept) := f.decls.partition fun d => (name d).any (omitted.contains ·)
  unless removed.filterMap name == omitted do reject default "unexpected Exps declarations"
  (linkAfter h base [{f with decls := kept}]).bind fun d => do
    verify d "Exps" exps
    let _ ← lists d
    let jobs := d.files.jobs.length - base.files.jobs.length
    unless jobs == 87 do reject default "unexpected Exps subset job count"
    return Json.mkObj [("omitted", toJson omitted), ("jobs", toJson jobs)]

private def collections {r D fs} (h : Hooks (some r) D) (read : Tests.SugarReading.Audit r D)
    (base : DevelopmentWith r D fs)
    (more : List Surface.File) : Check Json := do
  let mut outcomes := []
  for f in more do
    let root := match linkAfter h base [f] with
      | .error e => toJson (toString e)
      | .ok d => toJson (d.files.jobs.length - base.files.jobs.length)
    outcomes := (f.filename, root) :: outcomes
  let fileOf : String → Check Surface.File := fun owner => do
    let some f := more.find? (fun f => f.filename.endsWith ("/" ++ owner.toLower ++ ".lem"))
      | reject default ("missing " ++ owner)
    return f
  let checked := fun (reconstruct : Bool) (owner : String) (spans : List (Nat × Nat)) (specs : String)
      (keys : List (String × Scheme)) => do
    let file := focus (← fileOf owner) spans
    let first :: bodies := file.decls | reject default "missing module import"
    let client ← if specs.isEmpty then pure file else do
      let extra ← Surface.parseFileNamed "signatures.lem" specs
      pure {file with decls := first :: (extra.decls ++ bodies)}
    (linkAfter h base [client]).bind fun d => do
      verify d owner keys
      if reconstruct then read d owner keys
      match owner with
      | "Exps" => lists d
      | "Pats3" => crossProducts d
      | _ => return Json.null
  let mut values := Json.null
  let mut products := Json.null
  for (owner, spans, keys) in slices do
    let got ← checked true owner spans "" keys
    if owner == "Exps" then values := got
    if owner == "Pats3" then products := got
  let larger ← expsSubset h base (← fileOf "Exps")
  let unsigned := fun owner spans keys =>
    match checked false owner spans "" keys with
    | .ok _ => "same schemes"
    | .error e => toString e
  let mut errors := []
  for (owner, spans, specs, keys) in signed do
    errors := (owner, toJson (unsigned owner spans keys)) :: errors
    let _ ← checked (owner == "Sets") owner spans specs keys
  -- A result signature of bool cannot fix the type of this hidden
  -- numeral. Report the original separately from the nat specialization.
  let f ← fileOf "Holtest"
  let spans := [(47,47)]
  let names := tests (mono .bool) [11]
  let hole := "(MEM) + LAST0 = 0"
  unless (f.source.splitOn hole).length == 2 do reject default "unexpected Holtest.test11"
  let spec ← Surface.parseFileNamed f.filename (f.source.replace hole "(MEM) + LAST0 = (0:nat)")
  (linkAfter h base [focus spec spans]).bind fun d => verify d "Holtest" names
  let test11 := Json.mkObj [("original", toJson (unsigned "Holtest" spans names)), ("withNat", toJson "bool")]
  let labels := fun (keys : List (String × Scheme)) => toJson (keys.map Prod.fst)
  return Json.mkObj [("wholeRoots", Json.mkObj outcomes), ("expsSubset", larger),
    ("lists", values), ("crossProducts", products),
    ("slices", Json.mkObj (slices.map fun (owner, _, keys) => (owner, labels keys))),
    ("withoutSignatures", Json.mkObj errors), ("Holtest.test11", test11),
    ("addedSignatures", Json.mkObj (signed.map fun (owner, _, _, keys) => (owner, labels keys)))]

private def inspect {r D} (strict covered : Hooks (some r) D)
    (read completed : Tests.SugarReading.Audit r D) (src probe : Surface.File)
    (fs more : List Surface.File) : Check Json :=
  (linkFilesWith _ _ strict fs).bind fun base => do
    unless base.order.length == 28 do reject default "unexpected import closure"
    let .error stop := linkAfter strict base [src] | reject default "incomplete do pattern accepted"
    unless stop.span.start.file == src.filename && stop.span.start.line == 50 &&
        stop.message == "do pattern requires coverage" do throw stop
    (linkAfter covered base [src,probe]).bind fun d => do
      let six := expected.zipIdx.map fun (s,i) => ("test" ++ toString (i+1),s)
      verify d "Do_notation" six
      completed d "Do_notation" six
      let (partialDo, totalDo) := six.partition (fun (name, _) => name == "test5")
      read d "Do_notation" totalDo
      if (read d "Do_notation" partialDo).isOk then
        reject default "strict reader accepted the completed do pattern"
      let some v := Shallow.value? d ["Samples","samples"] (mono (.list (.list .nat)))
        | reject default "missing do probes"
      let got : List (List Nat) := v.apply Fin.elim0
      unless got == [[4],[],[],[3],[1,1,1],[10],[14],[],[]] do reject default "wrong do results"
      let report ← collections strict read base more
      let count := six.length + (slices.map (fun (_, _, keys) => keys.length)).sum + setNames.length
      return report.mergeObj (.mkObj [("imports", toJson fs.length), ("importJobs", toJson base.files.jobs.length),
        ("strict", toJson (toString stop)), ("do", toJson got), ("readBodies", toJson count)])

private def prepared {t : Surface.Target} (p : Standard.Prepared t) {r : Rules}
    (impl : Elaboration.Adapter r p.types) (inc : Component p.rules r p.types)
    (src probe : Surface.File) (fs more : List Surface.File) : Check Json :=
  let _ := p.types
  let miss := Sugar.Standard.completion p uncovered
  let b := Basis.onWith miss (Single.symbolEq Sugar.arbitraryScheme)
  let c : (b p.types).frag.Const Sugar.arbitraryScheme := ⟨.fresh, rfl⟩
  let strict := impl _ (Sugar.Standard.original b r)
  let cases := Sugar.Standard.completeDo p b c (Sugar.Standard.extendComponent b inc) strict
  let host := inc.trans (Sugar.Standard.original b r)
  inspect strict cases (Tests.SugarReading.verify p host strict none)
    (Tests.SugarReading.verify p host cases (some (.inr c))) src probe fs more

private def checkWith (t : Surface.Target) (profile : Standard.Profile t)
    (table : Unfoldr.Supply outside) (src : Surface.File) (fs more : List Surface.File) : Check Json :=
  (Surface.parseFileNamed "samples.lem" client).bind fun probe =>
  (Standard.prepare t (fs ++ [src, probe] ++ more) (profile := profile)).bind fun p =>
  -- The host must run at the enlarged primitive basis. Use the
  -- supplements' adapters and inclusions before specializing the hooks.
  match t, p with
  | .hol, p =>
    let u := Unfoldr.adapterWith table .hol p.groups
    let inc := (Indreln.Source.Comparison.Setup.overOrdered p arb u rfl).incl
    prepared p (u.combine (Library.Collections.Ordered.adapter p arb) rfl) inc src probe fs more
  | t, p =>
    let u := Unfoldr.adapterWith table t p.groups
    prepared p (u.combine p.adapter rfl) (Indreln.Source.Comparison.Setup.combined p u rfl).incl
      src probe fs more

private def replay (t : Surface.Target) (paths : List String) :=
  checkWith t (Tests.Supplements.profile t paths) guarded

private theorem replay_eq (t : Surface.Target) (paths : List String)
    (widths : (Tests.Supplements.extras t paths).contains "widths" = true) :
    replay t paths = checkWith t {Standard.mathematical t with words? := some Library.Word.Configuration.release}
      ⟨Unfoldr.table outside, rfl⟩ := by
  simp only [replay, Tests.Supplements.profile_eq, Tests.Supplements.options, widths, ↓reduceIte]
  rfl

public def main (args : List String) : IO Unit := do
  let dir :: which :: deps := args | throw (IO.userError "expected pin, selection and dependencies")
  unless which == "hol" || which == "isabelle" do throw (IO.userError "unknown selection")
  let path := "tests/ident_backend/do_notation.lem"
  let read := fun (file : String) => do
    return (file, ← IO.FS.readFile (System.FilePath.mk dir / file))
  let ss ← (path :: deps).mapM read
  let src :: fs ← IO.ofExcept ((parseSources ss).mapError toString) | throw (IO.userError "missing root")
  let extras := ["tests/ident_backend/basic_exprs.lem"] ++
    ["exps", "sets", "holtest", "pats3", "typing_problems", "warn"].map ("tests/backends/" ++ · ++ ".lem")
  let xx ← extras.mapM read
  let more ← IO.ofExcept ((parseSources xx).mapError toString)
  let t : Surface.Target := if which == "hol" then .hol else .isabelle
  let required := ["unfoldr", "widths"] ++ if t == .hol then ["orderedARB"] else []
  unless Tests.Supplements.extras t deps == required do throw (IO.userError "unexpected library supplements")
  let report ← IO.ofExcept ((replay t deps src fs more).mapError toString)
  IO.println report.compress
