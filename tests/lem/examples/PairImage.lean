module

import Lean.Data.Json
import all Silmaril.Logic.Lem.Shallow.Standard
import Silmaril.Logic.Lem.Shallow.Batch
import Silmaril.Logic.Lem.Shallow.Targets
import all Silmaril.Logic.Lem.Sugar.Source.Names
import all Init.Data.List.Sort.Basic
import all Init.Data.ByteArray.Lex
import all Init.Data.Array.Lex
import all Init.Data.Order.Factories
import Silmaril.Logic.Lem.Elaboration.Resolve.Restriction.Thms
import Silmaril.Logic.Lem.Pattern.Partial.Image
meta import Lean.Util.CollectAxioms

/-! # Restrict a relation to the pairs with both endpoints in a set

Reduced files for relation filtering and composition. The import lines are local. The declarations
are from rems-project/lem at 3802cb04b53d5f1096a464e51ecbfb2a750a7ccd.
See NOTICES/Lem/LICENSE.
-/

namespace Silmaril.Logic.Lem.Tests.PairImage
open scoped Shallow
open Core Elaboration

set_option maxRecDepth 10000
set_option Elab.async false

private def basic := lem_files% ["basic_classes.lem" =>
"class ( Eq 'a )\x20
  val (=) [`isEqual`] : 'a -> 'a -> bool
  val (<>) [`isInequal`] : 'a -> 'a -> bool
end
type ordering = LT | EQ | GT
class ( SetType 'a )\x20
  val {ocaml;coq} setElemCompare : 'a -> 'a -> ordering
end
val pairCompare : forall 'a 'b. ('a -> 'a -> ordering) -> ('b -> 'b -> ordering) -> ('a * 'b) -> ('a * 'b) -> ordering
let pairCompare cmpa cmpb (a1, b1) (a2, b2) =
  match cmpa a1 a2 with
    | LT -> LT
    | GT -> GT
    | EQ -> cmpb b1 b2
  end
instance forall 'a 'b. SetType 'a, SetType 'b => (SetType ('a * 'b))
  let setElemCompare = pairCompare setElemCompare setElemCompare
end"]

private def ppc := lem_files% ["machineDefAxiomaticCore.lem" =>
  "open import Set Bool
let restrict_relation_set rel s =\x20
  { (x,x') | forall ((x,x') IN rel) | x IN s && x' IN s }",
  "set.lem" =>
"open import Basic_classes
val (IN) [`member`] : forall 'a. SetType 'a => 'a -> set 'a -> bool\x20
declare isabelle target_rep function member = infix `\\<in>`
declare hol      target_rep function member = infix `IN`",
  "bool.lem" =>
"val (&&) [`and`] : bool -> bool -> bool
let (&&) b1 b2 = match (b1, b2) with
  | (true, true) -> true
  | _ -> false
end"]

private def query := basic.append ppc

def key := ["MachineDefAxiomaticCore", "restrict_relation_set"]

def sig : Scheme :=
  let a := Ty.param (0 : Fin 1)
  let r := Sugar.Sets.ty (.prod a a)
  ⟨1, .arr .bool (.arr r (.arr (Sugar.Sets.ty a) r))⟩

variable (t : Surface.Target) (ok : t = .hol ∨ t = .isabelle)

noncomputable section
include ok in
theorem checked : (Standard.linkFiles t query.val (some Standard.fullPredicates)).toOption.isSome := by
  rcases ok with rfl | rfl <;> lem_rfl

def linked := query.standardWith t (some Standard.fullPredicates) (checked t ok)
theorem linked_ok : Standard.linkSources t _ (some Standard.fullPredicates) = .ok (linked t ok) :=
  query.standardWith_ok (checked t ok)

def ref := (Shallow.value? (linked t ok).development key sig).get (by rcases ok with rfl | rfl <;> lem_rfl)

variable (A : HOL.Pointed) (d : Bool) (r : A.carrier × A.carrier → Bool) (s : A.carrier → Bool)

def observe (f : @Val 1 (linked t ok).prepared.types (fun _ => A) sig.body) : A.carrier × A.carrier → Bool :=
  let plan := (linked t ok).prepared
  let _ := plan.types
  let δ : TyEnv 1 := fun _ => A
  let kr := Sugar.Sets.carrier plan.sets δ (.prod (.param 0) (.param 0))
  let ks := Sugar.Sets.carrier plan.sets δ (.param 0)
  cast kr (f d (cast kr.symm r) (cast ks.symm s))

def restrict := observe t ok A d r s ((ref t ok).apply (fun _ => A))

private def both :=
  ((Shallow.value? (linked t ok).development ["Bool", "&&"]
    ⟨0, .arr .bool (.arr .bool .bool)⟩).get (by rcases ok with rfl | rfl <;> lem_rfl)).apply Fin.elim0

private theorem both_spec (x y : Bool) : both t ok x y = (x && y) := by
  rcases ok with rfl | rfl <;> cases x <;> cases y <;> lem_rfl

-- Use the same product quantifier and componentwise equality as the pair pattern.
section
attribute [local instance] TypeModel.unit
private abbrev Pair := (Ty.param (0 : Fin 1)).prod (.param 0)
private abbrev M := Indreln.Compile.model Lists.model
private def L : Sugar.Library M := ⟨⟨Hom.left.comp Hom.right, rfl⟩, ⟨Hom.left, rfl⟩⟩
private def Q : Sugar.Full M := ⟨Hom.right.comp Hom.right, rfl⟩
private abbrev l : Pattern.Locals 1 := [("pred", Sugar.setTy Pair), ("rel", Sugar.setTy Pair)]
private def e : Sugar.Expr M l (Sugar.setTy Pair) :=
  let pred : Term _ (l.ctx.push Pair) .bool := .app (a := Pair) (.var 1) (.var 0)
  let elem : Term _ (l.ctx.push Pair) Pair := .var (Γ := l.ctx.push Pair) 0
  .image (.set (.prod (.full Q) (.full Q)) (.var 1)) (.bind "xy")
    (.guard pred (.set (.prod (.full Q) (.full Q)) [elem]) (.set (.prod (.full Q) (.full Q)) []))

variable (g : A.carrier × A.carrier → Bool)

private def env : Env (fun _ => A) l.ctx := Fin.cases g (Fin.cases r (fun i => i.elim0))

private def filterPairs : A.carrier × A.carrier → Bool := (e.lower L).eval M _ (env A r g)

private theorem filter_mem (y : A.carrier × A.carrier) :
    filterPairs A r g y = true ↔ r y = true ∧ g y = true := by
  unfold filterPairs e
  erw [Pattern.Partial.guardedImage _ (env A r g) _ _ _ _ _ _ _ (fun _ _ _ _ _ _ => Iff.rfl)]
  constructor
  · rintro ⟨x, σ, hx, hσ, hg, he⟩
    cases hσ
    change x = y at he
    subst x
    exact ⟨hx, hg⟩
  · rintro ⟨hy, hg⟩
    exact ⟨y, _, hy, rfl, hg, rfl⟩
end

private theorem code :
    restrict t ok A d r s = filterPairs A r (fun z => both t ok (s z.1) (s z.2)) := by
  rcases ok with rfl | rfl <;> lem_rfl

/-- The dictionary has no selected fields on either target. -/
theorem member (x y : A.carrier) :
    restrict t ok A d r s (x, y) = true ↔ r (x, y) = true ∧ s x = true ∧ s y = true := by
  erw [code, filter_mem, both_spec, Bool.and_eq_true]

theorem saved : ((linked t ok).development.world.bodyAt (ref t ok).key).isSome := by
  rcases ok with rfl | rfl <;> lem_rfl

theorem targets (v : HOL4.FromLem.Family.Vocabulary 1) :
    observe t ok A d r s ((ref t ok).readHOL4 (saved t ok) v "restrict" (fun _ => A)) = restrict t ok A d r s ∧
    observe t ok A d r s ((ref t ok).readIsabelle (saved t ok) (fun _ => A)) = restrict t ok A d r s :=
  ⟨congrArg (observe t ok A d r s) ((ref t ok).readHOL4_eq ..),
   congrArg (observe t ok A d r s) ((ref t ok).readIsabelle_eq ..)⟩

end

open Classes.Adapter

private def cmm := lem_files% ["cmm.lem" => "open import Basic_classes
let compose R1 R2 =
    { (w,z) | forall ((w,x) IN R1) ((y,z) IN R2) | (x = y) }"]

private def composition := basic.append cmm

private def compositionSig : Core.Scheme :=
  let r := fun (i j : Fin 3) => Sugar.Sets.ty (.prod (.param i) (.param j))
  ⟨3, .arr (r 0 1) (.arr (r 1 2) (r 0 2))⟩

private def inspectComposition {t : Surface.Target} {inputs} (p : Standard.Prepared t)
    (linked : Elaboration.DevelopmentWith p.rules p.types inputs) : Bool :=
  let notes := p.classes.readNotes (w := linked.world) linked.files.extension.rules_eq
  let key := ["Cmm", "compose"]
  let q := (inventory notes (publicNames linked.exports)).context.qualified.lookup key
  q.any fun v =>
    (linked.world.bodyAt key).isSome && decide (v.plain = compositionSig) &&
      v.needs.map (fun r => (r.cls.path, r.param.val)) ==
        [(["Basic_classes", "Eq"], 1), (["Basic_classes", "SetType"], 0), (["Basic_classes", "SetType"], 2)]

theorem compose_inferred (t : Surface.Target) (ok : t = .hol ∨ t = .isabelle)
    (q : (D : Core.TypeModel) → Standard.Predicates D) :
    ((Standard.linkFiles t composition.val (some q)).map fun b => inspectComposition b.1 b.2) = .ok true := by
  rcases ok with rfl | rfl <;> lem_rfl

run_elab do
  for n in [``Restriction.PairImage.proposal_iff, ``linked_ok, ``member, ``targets, ``compose_inferred] do
    for ax in ← Lean.collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} uses unexpected axiom {ax}"

private def sources {ss} (_ : Shallow.Parsed ss) := ss

end Silmaril.Logic.Lem.Tests.PairImage

open Silmaril.Logic.Lem.Tests.PairImage in
public def main : IO Unit :=
  IO.println (Lean.toJson (sources query ++ sources cmm)).compress
