module

import Silmaril.Logic.Lem.Numeric.Class.Whole.Read
meta import Silmaril.Logic.Lem.Numeric.Class.Whole.Read
import all Silmaril.Logic.Lem.Shallow.Standard
import Silmaril.Logic.Lem.Classes.Reconstruction.Declarations.Standard
meta import Silmaril.Logic.Lem.Classes.Reconstruction.Declarations.Standard
meta import Lean.Util.CollectAxioms

/-! # Type and length predicates in one checked family and its clients -/

namespace Silmaril.Logic.Lem.Numeric.Class.Whole.MixedTests
open scoped Shallow
variable {t : Surface.Target} (ht : t = .hol ∨ t = .isabelle)

private def files := lem_files% ["mixed.lem" => "class (Has 'a) val keep : 'a -> bool end
class (C ''n) val test : vector bool ''n -> bool end
val both : forall 'a ''n. Has 'a, C ''n; ''n >= 1 => 'a -> vector bool ''n -> bool
let both x xs = if keep x then test xs else xs.[0]
instance (Has bool) let keep b = b end
instance (C 2) let test xs = xs.[1] end
assert yes : both true [|false;true|]"]

private def plan := (Shallow.success (Standard.prepare t files.val)
  (by rcases ht with rfl | rfl <;> lem_rfl)).val

private def checked := files.link _ _ (standard (plan ht)).hooks (by rcases ht with rfl | rfl <;> lem_rfl)
-- The checked prefix already suffices for the family equation.
private def familyJob (name : String) : Elaboration.Job → Bool
  | .install _ d p => site d p && p.families == [name]
  | _ => false

private theorem issued : ((checked ht).development.files.jobs.map (familyJob "both")) =
    [false, false, false, true, false, false, false] := by rcases ht with rfl | rfl <;> lem_rfl

private def Covered (name : String) (p : Standard.Prepared t) {fs} (b : Elaboration.DevelopmentWith (policy p) p.types fs) :=
  ∃ (w : Elaboration.World) (s : Elaboration.Scope) (d : Surface.Decl) (pub : Elaboration.Publication)
    (i : Elaboration.CheckedInstallation w s d pub) (_ : Elaboration.Extension i.world b.world)
    (x : Reconstruction.Whole.Installation (combined p) i.extension s d pub),
    Elaboration.Job.install s d pub ∈ b.files.jobs ∧ pub.families = [name] ∧ law p x

private theorem covers {name : String} {p : Standard.Prepared t} {fs} {b : Elaboration.DevelopmentWith (policy p) p.types fs}
    (found : true ∈ b.files.jobs.map (familyJob name)) : Covered name p b := by
  obtain ⟨j, hj, h⟩ := List.mem_map.mp found
  cases j <;> try contradiction
  case install s d pub =>
    obtain ⟨mark, eqName⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨w, i, f, x, eq⟩ := linked p b hj mark
    exact ⟨w, s, d, pub, i, f, x, hj, eq_of_beq eqName, eq⟩

private theorem covered : Covered "both" (plan ht) (checked ht).development :=
  covers (by rw [issued ht]; simp)

-- The explicit vector carriers also allow kernel reduction of
-- the resulting function on completely arbitrary inputs.
private abbrev D := Vector.types .unit
private def use (t : Surface.Target) :=
  let eq : (Class.rules t).target = (Adapter.Constrained.combined t .unit).target := rfl
  let a := Elaboration.Component.left (D := D) eq
  let b := Elaboration.Component.right (D := D) eq
  let e1 : (Adapter.rules t .unit).target = (Classes.Adapter.rules t).target := rfl
  let e2 : ((Adapter.rules t .unit).union (Classes.Adapter.rules t) e1).target =
      (Adapter.Constrained.rules t .unit).target := rfl
  let num := ((Elaboration.Component.left e1).trans (.left e2)).trans b
  let cls := ((Elaboration.Component.right e1).trans (.left e2)).trans b
  let mix := (Elaboration.Component.right e2).trans b
  let families := Qualified.hooks a num rfl (classes := fun _ hr => some (Adapter.Constrained.site cls mix hr))
  (Class.hooks a).orElse (families.orElse (Adapter.Constrained.adapter t .unit _ b))

private def small := files.link _ D (use t) (by rcases ht with rfl | rfl <;> lem_rfl)
private abbrev keep : Ty 1 1 := .arr (.param 0) .bool
private abbrev test : Ty 1 1 := .arr (.vector .bool (.var 0)) .bool
private abbrev profile : FamilyProfile := ⟨1, 1,
  ⟨[.le (.lit 1) (.var 0)], .arr (.prod keep .bool) (.arr (.prod test .bool) (.arr (.param 0) test))⟩⟩
private def fam := (Shallow.family? (small ht).development ["Mixed", "both"] profile).get
    (by rcases ht with rfl | rfl <;> lem_rfl)

private theorem positive (ν : Assignment 1) : Satisfies profile.scheme.ranges ν ↔ 0 < ν 0 := by
  simp [Satisfies, Constraint.holds, profile, Core.NumExpr.eval]
  omega

private theorem entire (ν : Assignment 1) (ok : Satisfies profile.scheme.ranges ν) (δ : Core.TyEnv 1)
    (x : (δ 0).carrier) (xs : Fin (ν 0) → Bool) (f : (δ 0).carrier → Bool) (g : (Fin (ν 0) → Bool) → Bool) (b c : Bool) :
    (fam ht).apply ν ok δ (f, b) (g, c) x xs = if f x then g xs else xs ⟨0, (positive ν).mp ok⟩ := by
  rcases ht with rfl | rfl <;> lem_rfl

-- A target-restricted body without a range or concrete factories. Width zero is admitted.
private def exactFiles := lem_files% ["exact.lem" => "class (D 'a) val pick : 'a -> bool end
class (C ''n) val run : vector bool ''n -> bool end
val test : forall 'a ''n. D 'a, C ''n => 'a -> vector bool ''n -> bool
let {isabelle} test x v = if pick x then run v else false"]
private def exactPlan := (Shallow.success (Standard.prepare .isabelle exactFiles.val) (by lem_rfl)).val
private def exactChecked := exactFiles.link _ _ (standard exactPlan).hooks (by lem_rfl)

private theorem exactIssued : (exactChecked.development.files.jobs.map (familyJob "test")) =
    [false, false, false, true] := by lem_rfl

private theorem exactCovered : Covered "test" exactPlan exactChecked.development :=
  covers (by rw [exactIssued]; simp)

private abbrev direct : FamilyProfile := ⟨1, 1,
  ⟨[], .arr (.prod keep .bool) (.arr (.prod test .bool) (.arr (.param 0) test))⟩⟩
private def smallExact := exactFiles.link _ D (use .isabelle) (by lem_rfl)
private def testFam := (Shallow.family? smallExact.development ["Exact", "test"] direct).get (by lem_rfl)

private theorem exactValue (n : Nat) (δ : Core.TyEnv 1) (x : (δ 0).carrier) (v : Fin n → Bool)
    (pick : (δ 0).carrier → Bool) (run : (Fin n → Bool) → Bool) (b c : Bool) :
    testFam.apply (fun _ => n) (by simp [Satisfies]) δ (pick, b) (run, c) x v =
      if pick x then run v else false := by lem_rfl

-- Require a reading of every job, including both factories and the
-- applications in the importing file. No declaration is filtered out.
private def both (p : Standard.Prepared t) :=
  (bundle p).union (.ofInstall (Classes.Reconstruction.Declarations.installReaderWith p (base p) 128 (standard p).hooks))

private def texts {ss} (_ : Shallow.Parsed ss) := ss

private def run (t : Surface.Target) (ss : Elaboration.Sources) : Except String (List Bool) := do
  let .ok fs := Elaboration.parseSources ss | .error "parse"
  let .ok p := Standard.prepare t fs | .error "prepare"
  match Elaboration.linkFilesWith _ _ (standard p).hooks fs with
  | .error e => .error e.message
  | .ok b =>
    if ((Expressions.reader p (both p).install).files? b.files rfl rfl).isSome then
      .ok (b.claims.map Elaboration.Claim.run)
    else .error "unread job"

private def client := "open import Mixed
module P = Mixed
val reverse : forall 'x ''w. P.C ''w, P.Has 'x; ''w >= 1 => 'x -> vector bool ''w -> bool
let reverse x xs = P.both x xs
let copy x xs = reverse x xs
assert keep : copy true [|false;true|]
assert drop : copy false [|false;true|]
assert start : copy false [|true;false|]"

-- Equal erased layouts, distinct ordinary class keys, and a call to
-- an earlier family with an ordinary predicate and no length predicate.
private def interleaved := "open import Mixed
class (Other 'a) val skip : 'a -> bool end
val earlier : forall 'a ''n. Other 'a => 'a -> vector bool ''n -> bool
let earlier x xs = skip x
val choose : forall 'a ''n. Has 'a, C ''n, Other 'a; ''n >= 1 => 'a -> vector bool ''n -> bool
let choose x xs = if earlier x xs then xs.[0] else both x xs
instance (Other bool) let skip b = false end
assert second : choose true [|false;true|]"

-- Reverse both parameter lists and interleave the same classes in a new order.
private def permuted := lem_files% ["permute.lem" => "open import Mixed
val branches : forall 'a 'b ''m ''n. Has 'a, C ''n, Has 'b, C ''m =>
  'a -> 'b -> vector bool ''m -> vector bool ''n -> bool
let branches x y a b = if keep x then test b else if keep y then test a else false
val reordered : forall 'y 'x ''r ''l. C ''l, Has 'x, C ''r, Has 'y =>
  'x -> 'y -> vector bool ''l -> vector bool ''r -> bool
let reordered left right l r = branches left right l r
instance (C 1) let test xs = xs.[0] end
assert right : reordered true false [|false|] [|false;true|]
assert left : reordered false true [|false|] [|false;true|]"]

private def inputs := files.append permuted
private def clientBuild := inputs.link _ D (use t) (by rcases ht with rfl | rfl <;> lem_rfl)

private abbrev xarg : Ty 2 2 := .param 1
private abbrev yarg : Ty 2 2 := .param 0
private abbrev lvec : Ty 2 2 := .vector .bool (.var 1)
private abbrev rvec : Ty 2 2 := .vector .bool (.var 0)
private abbrev dict (a : Ty 2 2) : Ty 2 2 := .prod (.arr a .bool) .bool

private abbrev order : FamilyProfile := ⟨2, 2, ⟨[],
  .arr (dict lvec) (.arr (dict xarg) (.arr (dict rvec) (.arr (dict yarg)
  (.arr xarg (.arr yarg (.arr lvec (.arr rvec .bool)))))))⟩⟩
private def reordered := (Shallow.family? (clientBuild ht).development ["Permute","reordered"] order).get
  (by rcases ht with rfl | rfl <;> lem_rfl)

-- Even two equal types or two equal widths can have different dictionary arguments.
private theorem reordered_eq (δ : Core.TyEnv 2) (ν : Assignment 2)
    (x : (δ 1).carrier) (y : (δ 0).carrier) (l : Fin (ν 1) → Bool) (r : Fin (ν 0) → Bool)
    (pickX : (δ 1).carrier → Bool) (pickY : (δ 0).carrier → Bool)
    (runL : (Fin (ν 1) → Bool) → Bool) (runR : (Fin (ν 0) → Bool) → Bool) (a b c d : Bool) :
    (reordered ht).apply ν (by simp [Satisfies]) δ (runL, a) (pickX, b) (runR, c) (pickY, d) x y l r =
      if pickX x then runR r else if pickY y then runL l else false := by
  rcases ht with rfl | rfl <;> lem_rfl

private def checks (t : Surface.Target) : Bool :=
  let ss := texts files
  let one := fun (before after : String) => run t (ss.map fun (f, s) => (f, s.replace before after))
  let rejected := fun (r : Except String (List Bool)) (reason : String) =>
    match r with | .ok _ => false | .error msg => msg == reason
  let unguarded := (texts exactFiles).map fun (f, s) => (f, s.replace "let {isabelle}" "let")
  (run t unguarded).toOption == some [] &&
    (run t (texts inputs)).toOption == some [true, true, false] &&
    (run t (ss ++ [("client.lem", client)])).toOption == some [true, true, false, true] &&
    (run t (ss ++ [("select.lem", interleaved)])).toOption == some [true, true] &&
    (one "Has 'a, C ''n" "C ''n, Has 'a").toOption == some [true] &&
    rejected (one "Has 'a, C ''n" "C ''n, Has 'a, Has 'a") "duplicate class constraint in numeric family" &&
    rejected (one "Has 'a, C ''n" "C 'a, Has ''n") "unknown type class" &&
    rejected (one "Has 'a, C ''n" "C ''n") "no type-class predicates in the numeric signature" &&
    rejected (one "instance (Has bool) let keep b = b end" "") "no type class instance for numeric family" &&
    rejected (one "instance (C 2) let test xs = xs.[1] end" "") "no numeric class instance at width 2" &&
    rejected (one "else xs.[0]" "else xs.[1]") "unproved strict index bound" &&
    rejected (one "''n >= 1" "''n >= 3") "unproved numeric instance constraints" &&
    rejected (one "instance (Has bool) let keep" "class (Other 'a) val also : 'a -> bool end instance (Other bool) let also")
      "no type class instance for numeric family" &&
    rejected (one "Has 'a, C ''n" "Has 'a, C ''m") "inline length class or unbound length parameter"

#guard (run .isabelle (texts exactFiles)).toOption == some []
#guard match run .hol (texts exactFiles) with
  | .error e => e == "no active numeric family definition for [\"Exact\", \"test\"]"
  | .ok _ => false
#guard checks .hol && checks .isabelle

run_cmd do
  for n in [``Adapter.Constrained.Dictionary.value_iff, ``Source.Meaning.Methods.of_inserted,
      ``Qualified.Constraints.ordered, ``Qualified.ordinary_binding, ``Qualified.Constraints.types,
      ``Qualified.Projects.of_lengths, ``Qualified.Use.ordinary_layout, ``Qualified.Use.correct, ``Qualified.reads_varying,
      ``Qualified.installed, ``Qualified.targets, ``issued, ``covered, ``entire,
      ``Qualified.arguments_installed, ``exactIssued, ``exactCovered, ``exactValue, ``reordered_eq] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext, ``Quot.sound, ``Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {n}"

end Silmaril.Logic.Lem.Numeric.Class.Whole.MixedTests
