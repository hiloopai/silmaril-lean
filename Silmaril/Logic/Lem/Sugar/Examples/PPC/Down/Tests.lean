module

import Silmaril.Logic.Lem.Sugar.Examples.PPC.Down.Denotation
import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Thms
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Standard.Carriers

/-! # Reduced imports, original qualified helper bodies and unsigned PPC closure -/

namespace Silmaril.Logic.Lem.Sugar.Examples.PPC.Down.Tests
open Core Elaboration Library.Collections
open scoped Shallow
set_option maxRecDepth 60000
set_option Elab.async false

-- Pinned excerpts from rems-project/lem 3802cb04b53d5f1096a464e51ecbfb2a750a7ccd.
-- PPC Utils is copyright 2010, 2011 INRIA, Susmit Sarkar, Peter Sewell
-- and Jade Alglave. See NOTICES/Lem/LICENSE.
private def files := lem_files% [
  "basic_classes.lem" => "type ordering = LT | EQ | GT
class ( SetType 'a )
  val {ocaml;coq} setElemCompare : 'a -> 'a -> ordering
end
class ( Eq 'a )
  val (=) [`isEqual`] : 'a -> 'a -> bool
  val (<>) [`isInequal`] : 'a -> 'a -> bool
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
end",
  "tuple.lem" => "val fst : forall 'a 'b. 'a * 'b -> 'a
let fst (v1, v2) = v1
val snd : forall 'a 'b. 'a * 'b -> 'b
let snd (v1, v2) = v2",
  "set.lem" => "open import Basic_classes
val (union) : forall 'a. SetType 'a => set 'a -> set 'a -> set 'a
val (IN) [`member`] : forall 'a. SetType 'a => 'a -> set 'a -> bool
val size : forall 'a. SetType 'a => set 'a -> nat
val isSubsetOf : forall 'a. SetType 'a => set 'a -> set 'a -> bool
let inline (subset) = isSubsetOf
val map : forall 'a 'b. SetType 'a, SetType 'b => ('a -> 'b) -> set 'a -> set 'b (* before image *)
let map f s = { f e | forall (e IN s) | true }",
  "relation.lem" => "open import Basic_classes Tuple Set
type rel 'a 'b = set ('a * 'b)
type rel_set 'a 'b = set ('a * 'b)
val relToSet : forall 'a 'b. SetType 'a, SetType 'b => rel 'a 'b -> rel_set 'a 'b
let inline relToSet s = s
val inRel : forall 'a 'b. SetType 'a, SetType 'b, Eq 'a, Eq 'b => 'a -> 'b -> rel 'a 'b -> bool
let inline inRel a b rel = (a, b) IN relToSet rel
val relDomain : forall 'a 'b. SetType 'a, SetType 'b => rel 'a 'b -> set 'a
let relDomain r = Set.map (fun x -> fst x) (relToSet r)
val relRange : forall 'a 'b. SetType 'a, SetType 'b => rel 'a 'b -> set 'b
let relRange r = Set.map (fun x -> snd x) (relToSet r)",
  "pervasives_extra.lem" => "include import Basic_classes Tuple Set",
  "machineDefUtils.lem" => "open import Pervasives_extra
import Relation
val domain : forall 'a 'b. SetType 'a,SetType 'b => Relation.rel 'a 'b -> set 'a
let domain = Relation.relDomain

val range : forall 'a 'b. SetType 'a, SetType 'b => Relation.rel 'a 'b -> set 'b
let range  = Relation.relRange

let rec fix (bound : nat) (f : set 'a -> set 'a) (x : set 'a) : set 'a =
  match bound with
  | 0 ->  x
  | bound' + 1 ->
      let fx = f x in
      if fx subset x then x
      else fix bound' f (fx union x)
  end

let immediate_predecessors r x =
  { x' | forall (x' IN domain r) | Relation.inRel x' x r }

let down_closure r x =
  let bound = Set.size (domain r union range r) in
  fix bound (fun xs ->
    {x' | forall (x' IN domain r) |
    exists (x IN xs). x' IN immediate_predecessors r x })
    ({x})"]

private def reversed {F : Fragment} (sub : F.Const Op.subset.profile.lower) :
    Term F (Recursion.Iteration.inputs .bool xsTy) .bool :=
  lem_app% (inst sub) [.var 2, .var 0, .app (a := xsTy) (.var 1) (.var 0)]

-- Same scheme, operators and dictionaries. The innermost occurrence
-- of x now refers to the seed, three binders out.
private def captured {D : TypeModel} {F : Fragment} {M : @Model D F} (k : Kit M) (c : Calls F) :
    Body F downQ.lower :=
  let pred := lem_app% (predOp c.pred) [.var 6, .var 6, .var 5, .var 5, .var 4, .var 3]
  let hit : Term F inner .bool := lem_app% (inst c.mem) [.var 5, .var 1, pred]
  let s : Term F (ctx.push xsTy) xsTy := lem_app% (diagonal c.dom) [.var 3, .var 3, .var 2]
  let f : Term F ctx (.arr xsTy xsTy) := .lam (k.image s (.var 0) (k.any (a := elt) (.var 1) hit))
  .lam (.lam (.lam (.lam (lem_app% (inst (s := fixQ.lower) c.fix) [.var 2, bound c, f, k.singleton (.var 0)]))))

-- Both SetType dictionaries have type Bool. Exchange just those two
-- arguments to the signed inRel, keeping the profile and all other calls.
private def swapped {D : TypeModel} {F : Fragment} {M : @Model D F}
    (k : Kit M) (dom : F.Const (projectQ 0).lower) (test : F.Const edgeQ.lower) : Body F predQ.lower :=
  let s : Term F predCtx (set A) := lem_app% (inst dom) [.var 3, .var 2, .var 1]
  let g : Term F (predCtx.push A) .bool :=
    lem_app% (inst test) [.var 3, .var 4, .var 6, .var 5, .var 0, .var 1, .var 2]
  .lam (.lam (.lam (.lam (.lam (.lam (k.image s (.var 0) g))))))

set_option maxHeartbeats 800000 in
private structure Replay (t : Surface.Target) (ss : Sources) where
  linked : Standard.Linked t ss
  cert : Verified linked.prepared (.refl _) linked.development
  declared : Source (.standard linked) (utils "down_closure") downQ
  recursiveSite : Fix (.standard linked)
  wrongStop : (Recursion.NatMatch.sameTerm linked.development.world cert.deps.fix.kernel.stop
    (reversed cert.deps.subset.ref.symbol)).isNone
  wrongOrder : (named? linked.prepared (.refl _) linked.development (utils "immediate_predecessors") predQ
    (swapped cert.deps.kit cert.deps.dom.ref.symbol cert.deps.inRel.ref.symbol)).isNone
  wrongScope : (named? linked.prepared (.refl _) linked.development (utils "down_closure") downQ
    (captured cert.deps.kit cert.deps.calls)).isNone

private noncomputable def replay (t : Surface.Target) {ss : Sources} (fs : Shallow.Parsed ss) :
    Option (Replay t ss) :=
  match Standard.linkFiles t fs.val (profile := Standard.mathematical t) with
  | .error _ => none
  | .ok ⟨p,b⟩ =>
    match Down.verify? p (.refl _) b with
    | none => none
    | some c =>
      if h : (Recursion.NatMatch.sameTerm b.world c.deps.fix.kernel.stop (reversed c.deps.subset.ref.symbol)).isNone ∧
          (named? p (.refl _) b (utils "immediate_predecessors") predQ
            (swapped c.deps.kit c.deps.dom.ref.symbol c.deps.inRel.ref.symbol)).isNone ∧
          (named? p (.refl _) b (utils "down_closure") downQ (captured c.deps.kit c.deps.calls)).isNone then
        let l : Standard.Linked t ss := ⟨p,fs.val,fs.property,b⟩
        match source (.standard l) (utils "down_closure") downQ, fix? (.standard l) with
        | .ok decl, some recSite => some ⟨l, c, decl, recSite, h.1, h.2.1, h.2.2⟩
        | _, _ => none
      else none

variable (t : Surface.Target) (on : t = .hol ∨ t = .isabelle)

private noncomputable def checked := (replay t files).get (by rcases on with rfl | rfl <;> lem_rfl)
attribute [local irreducible] checked

private abbrev nums : TyEnv 1 := fun _ => ⟨Nat,0⟩

private def R : Set (Nat × Nat) := {(1,2), (2,3)}

private theorem finite_R : (endpoints R).Finite :=
  let fin : R.Finite := (Set.finite_singleton _).insert _
  (fin.image Prod.fst).union (fin.image Prod.snd)

private theorem two_steps : reaches R 1 3 :=
  .tail (b := 2) (.single (show (1,2) ∈ R by simp [R])) (show (2,3) ∈ R by simp [R])

example :
    let s := (checked t on).recursiveSite
    Recursion.Iteration.RealizedAt s.origin.site.before s.origin.site.scope [s.binding] s.origin.site.suffix.reductFrame :=
  (checked t on).recursiveSite.realized ((checked t on).linked.prepared.governsRecursion ..)

-- The original declaration recovers the strict two-step predecessor for any Eq dictionary,
-- including a pair of methods that reject every input.
private theorem viaSource (e : @Val _ (checked t on).linked.prepared.types nums (cmpTy elt)) (d : Bool) :
    let c := checked t on
    let h := c.linked.prepared.carriers
    (1 : Nat) ∈ h.elts nums elt (c.declared.eval nums e d (h.encode nums (elt.prod elt) R) (3 : Nat)) := by
  let c := checked t on
  have law := c.cert.mem (Client.Schemas.standard _) nums e d
    (c.linked.prepared.carriers.encode nums (elt.prod elt) R) (3 : Nat) (1 : Nat)
  erw [edges, Carriers.elts_encode] at law
  dsimp only
  erw [c.declared.eval_eq c.cert.code.ref c.cert.code.canonical]
  exact (law finite_R).mpr two_steps

example :
    let c := checked t on
    letI := c.linked.prepared.types
    let h := c.linked.prepared.carriers
    ∃ src : c.declared.RHS, ∀ ds, ∃ v, c.declared.denotes src nums ds v ∧
      (1 : Nat) ∈ h.elts nums elt (v (h.encode nums (elt.prod elt) R) (3 : Nat)) := by
  let c := checked t on
  obtain ⟨src, _, law⟩ := c.declared.denotation c.cert.code.ref c.cert.code.canonical
  erw [← c.declared.eval_eq c.cert.code.ref c.cert.code.canonical] at law
  exact ⟨src, fun ds => ⟨_, (law nums ds _).mpr rfl, viaSource t on (ds (0 : Fin 2)) (ds (1 : Fin 2))⟩⟩

end Silmaril.Logic.Lem.Sugar.Examples.PPC.Down.Tests
