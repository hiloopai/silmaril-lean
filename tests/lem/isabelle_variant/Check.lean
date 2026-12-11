module

import tests.lem.library.numbers.Logical
meta import tests.lem.library.numbers.Logical
import Silmaril.Logic.Lem.ToIsabelle.Variant.Regular.Linked
meta import Silmaril.Logic.Lem.ToIsabelle.Variant.Regular.Linked
import Silmaril.Logic.Lem.ToIsabelle.Equations
import Silmaril.Logic.Lem.ToIsabelle.Basic.Order
meta import Silmaril.Logic.Lem.ToIsabelle.Basic.Order
import Silmaril.Logic.Lem.ToIsabelle.Tuple.Imports
meta import Silmaril.Logic.Lem.ToIsabelle.Tuple.Imports
meta import Lean.Util.CollectAxioms

/-! # Checking both imports and definition bodies in the final frame

The test reads the complete Bool and Basic_classes. A successful comparison
carries the native shape of the polymorphic request and two Isabelle/HOL
equations. The checks never call the full predicate implementation.
-/

open Silmaril.Logic Lem Core ToIsabelle Elaboration
open Datatype.Adapter (anchor)
open Variant.Regular
open Standard.VerifiedTargets (unfoldTerm primitivesOnly unfold_eval)

private abbrev orderHead := Directives.Linker.OrderingTokens.head
private abbrev order : Ty 0 := .named orderHead anchor Ty.param
private abbrev H (old : List TypeCtor) : Datatype.Header := ⟨["Grove"], ["tree", "branch"], 1, 0, old⟩

variable {old : List TypeCtor} (ok : orderHead ∈ old)

private abbrev label : (H old).Atom := ⟨.param 0, trivial⟩
private abbrev ordering : (H old).Atom :=
  ⟨.named orderHead (Datatype.Template.lengthArgs []) (Datatype.Template.arguments []), ⟨ok, fun i => i.elim0⟩⟩

private def group : Datatype.Group (H old) :=
  ⟨fun i => if i.val = 0 then
    .variant ["Tip", "Fork"] fun c => if c.val = 0 then
      ⟨1, fun _ => .atom label⟩ else ⟨1, fun _ => .prod (.member 0) (.list (.member 1))⟩
    else .variant ["Bud", "Link"] fun c => if c.val = 0 then
      ⟨0, Fin.elim0⟩ else ⟨2, fun j => if j.val = 0 then .atom (ordering ok) else .member 0⟩⟩

private abbrev schema : Datatype.Adapter.Schema := ⟨H old, group ok⟩

private abbrev param : Ty 1 := .param 0
private abbrev tree := (H []).self anchor 0
private abbrev branch := (H []).self anchor 1
private abbrev tip : Scheme := ⟨1, .arr param tree⟩
private abbrev fork : Scheme := ⟨1, .arr (.prod tree (.list branch)) tree⟩
private abbrev bud : Scheme := ⟨1, branch⟩
private abbrev linkTy : Scheme := ⟨1, .arr (order.subst (fun _ => .bool)) (.arr tree branch)⟩
private abbrev pickTy : Scheme := ⟨1, .arr param (.arr tree param)⟩
private abbrev twiceTy : Scheme := ⟨1, .arr param (tree.subst (fun _ => tree))⟩

variable {ss : Sources} (d : Standard.Linked .isabelle ss)

private abbrev Named (w : World) (k : Key) (s : Scheme) :=
  {z : w.frag.Const s // w.lookup k = some ⟨s, z⟩}

private def named (k : Key) (s : Scheme) : Option (Named d.development.world k s) := do
  let v ← Shallow.value? d.development k s
  if eq : v.key = k then return ⟨v.symbol, (congrArg _ eq.symm).trans v.found⟩ else none

private structure Constructors (w : World) where
  tip : Named w ["Grove", "Tip"] tip
  fork : Named w ["Grove", "Fork"] fork
  bud : Named w ["Grove", "Bud"] bud
  link : Named w ["Grove", "Link"] linkTy
  gt : Named w ["Basic_classes", "GT"] ⟨0, order⟩

variable {w : World} (C : Constructors w)

private def template : Body w.frag tip :=
  let Γ := (show Ctx 1 0 from Fin.elim0).push param
  let leaf : Term w.frag Γ tree := .app (.global ⟨_, C.tip.val, Ty.param⟩) (.var 0)
  let cell : Term w.frag Γ branch :=
    .app (.app (.global ⟨_, C.link.val, Ty.param⟩) (.global ⟨_, C.gt.val, fun _ => .bool⟩)) leaf
  let last : Term w.frag Γ branch := .global ⟨_, C.bud.val, Ty.param⟩
  let cons := (Lists.cons (Γ := Γ) branch).map w.lists
  let nil := (Lists.nil (Γ := Γ) branch).map w.lists
  let xs := (cons.app cell).app ((cons.app last).app nil)
  let payload := (((Data.pair tree (.list branch)).map w.data).app leaf).app xs
  .lam (.app (.global ⟨_, C.fork.val, Ty.param⟩) payload)

private abbrev δ₀ : TyEnv 0 := fun _ => ⟨Bool, false⟩
variable {ok} {prior : List TypeCtor}
  (E : Variant.Exported w (schema ok)) (O : Variant.Exported w (Basic.Order.schema prior))
  (δ : TyEnv 1) (x : (δ 0).carrier)

private abbrev sourceTip : @Val _ w.types δ tree :=
  E.layout.make anchor δ 0 (0 : Fin 2) (fun _ => x)

private abbrev sourceGT : @Val _ w.types δ₀ order :=
  O.layout.make anchor δ₀ (0 : Fin 1) (2 : Fin 3) (fun i : Fin 0 => i.elim0)

private abbrev sourceLink : @Val _ w.types δ branch :=
  letI := w.types
  E.layout.make anchor δ 1 (1 : Fin 2) (Datatype.Payload.decode δ _ (sourceGT O, sourceTip E δ x))

private abbrev sourceBud : @Val _ w.types δ branch :=
  E.layout.make anchor δ 1 (0 : Fin 2) (fun i : Fin 0 => i.elim0)

/-- The pattern views and the named constructors must agree on this value. -/
private def source : @Val _ w.types δ tree :=
  E.layout.make anchor δ 0 (1 : Fin 2) (fun _ => (sourceTip E δ x, [sourceLink E O δ x, sourceBud E δ]))

private theorem request_eq (rules : w.rules.isSome) :
    letI := w.types
    (template C).value w.runtime δ x = source E O δ x := by
  let _ := w.types
  have et := E.atSymbol (i := (0 : Fin 2)) (c := (0 : Fin 2)) (x := "Tip") rfl rfl C.tip.property δ (fun _ => x)
  have ef := E.atSymbol (i := (0 : Fin 2)) (c := (1 : Fin 2)) (x := "Fork") rfl rfl C.fork.property δ
  have eb := E.atSymbol (i := (1 : Fin 2)) (c := (0 : Fin 2)) (x := "Bud") rfl rfl
    C.bud.property δ (fun i : Fin 0 => i.elim0)
  have ek := E.atSymbol (i := (1 : Fin 2)) (c := (1 : Fin 2)) (x := "Link") rfl rfl C.link.property δ
  have eg := O.atSymbol (i := (0 : Fin 1)) (c := (2 : Fin 3)) (x := "GT") rfl rfl
    C.gt.property δ₀ (fun i : Fin 0 => i.elim0)
  simp only [template, Term.value, Term.eval, Term.eval_map, w.listsLaw rules,
    Lists.eval_cons, Lists.eval_nil]
  erw [Term.eval_map, w.dataLaw rules, Data.eval_pair]
  let t := w.runtime _ C.tip.val δ x
  let g := w.runtime _ C.gt.val δ₀
  let b := w.runtime _ C.bud.val δ
  let k := w.runtime _ C.link.val δ g t
  change w.runtime _ C.fork.val δ (t, [k, b]) = _
  have ce : k = E.layout.make anchor δ 1 (1 : Fin 2) (Datatype.Payload.decode δ _ (g, t)) :=
    ek (Datatype.Payload.decode δ _ (g, t))
  refine (ef (fun _ => (t, [k, b]))).trans ?_
  change t = _ at et
  change g = _ at eg
  change b = _ at eb
  rw [ce, et, eg, eb]
  rfl

section
variable {V : (H old).Atom → Type} (e : ∀ a, (H old).values w.types anchor δ a ≃ V a)

private def request (y : V label) (g : V (ordering ok)) : Member (group ok) V 0 :=
  let t := ctor (group ok) V 0 (0 : Fin 2) (fun _ => y)
  let k := ctor (group ok) V 1 (1 : Fin 2) (consArg g (fun _ => t))
  let b := ctor (group ok) V 1 (0 : Fin 2) (fun i : Fin 0 => i.elim0)
  ctor (group ok) V 0 (1 : Fin 2) (fun _ => (t, [k, b]))

private noncomputable def orderMap : Ordering ≃ V (ordering ok) :=
  Equiv.ulift.symm.trans ((Basic.Order.coordinates.{0} O.layout anchor δ₀).symm.trans (e (ordering ok)))

private theorem shape :
    coordinates E.layout e (.member 0) (source E O δ x) =
      request (ok := ok) (e label x) (orderMap O δ e .gt) := by
  let _ := w.types
  let T := coordinates E.layout e (.member 0)
  let B := coordinates E.layout e (.member 1)
  let g := sourceGT O
  let t := sourceTip E δ x
  let k := sourceLink E O δ x
  let b := sourceBud E δ
  have gt : e (ordering ok) g = orderMap O δ e .gt :=
    congrArg (e (ordering ok))
      ((Basic.Order.coordinates.{0} O.layout anchor δ₀).eq_symm_apply.mpr (Basic.Order.make _ _ _ _ _))
  have leaf : T t = ctor (group ok) V 0 (0 : Fin 2) (fun _ => e label x) := make E.layout e 0 (0 : Fin 2) _
  have last : B b = ctor (group ok) V 1 (0 : Fin 2) (fun i : Fin 0 => i.elim0) := by
    refine (make E.layout e 1 (0 : Fin 2) _).trans (congrArg _ (funext fun i : Fin 0 => i.elim0))
  have cell : B k = ctor (group ok) V 1 (1 : Fin 2) (consArg (orderMap O δ e .gt) (fun _ => T t)) := by
    refine (make E.layout e 1 (1 : Fin 2) _).trans (congrArg _ (funext ?_))
    exact Fin.cases gt (fun j => Fin.cases rfl (fun a => a.elim0) j)
  refine (make E.layout e 0 (1 : Fin 2) _).trans ?_
  change ctor (group ok) V 0 (1 : Fin 2) (fun _ => (T t, [B k, B b])) = _
  rw [cell, leaf, last]
  rfl
end

private def tests : Pattern.Linker.Imports d.development.world.frame :=
  let p := d.prepared
  let owner := (Component.right (a := p.viewRules) (b := Pattern.Linker.rulesWith p.patterns .isabelle p.types) rfl).trans
    (p.casePart (p.syntaxPart p.expressionPart))
  Pattern.Linker.imports owner d.development.files.extension.rules_eq d.development.files.extension.types_eq

section
variable (G : Variant.Exported d.development.world (schema ok))
  (A : Variant.Exported d.development.world (Basic.Order.schema prior))

/-- Use the compiler's own pattern views and first-row bindings. -/
private def row : letI := d.development.world.types
    Pattern.Pat d.development.world.runtime tree :=
  letI := d.development.world.types
  let lib := tests d
  let D := Pattern.Includes.mk _ lib.dataLaw
  let I := imports d G.layout
  let tip := Datatype.Group.view I anchor 0 (0 : Fin 2) Ty.param (Nat.succ_ne_zero _)
  let fork := Datatype.Group.view I anchor 0 (1 : Fin 2) Ty.param (Nat.succ_ne_zero _)
  let link := Datatype.Group.view I anchor 1 (1 : Fin 2) Ty.param (Nat.succ_ne_zero _)
  let bud := Datatype.Group.constant I anchor 1 (0 : Fin 2) Ty.param rfl
  let gt : Pattern.Constant _ (order.subst (fun _ => .bool) : Ty 1) :=
    Datatype.Group.constant (imports d A.layout) anchor (0 : Fin 1) (2 : Fin 3) (fun _ => .bool) rfl
  let cell := Pattern.Pat.via link (.pair D gt.pat (.via tip (.bind "v")))
  .via fork (.pair D .wild (.sequence D lib.tests [cell, bud.pat]))

private def pick : Body d.development.world.frag pickTy :=
  letI := d.development.world.types
  let D := Pattern.Includes.mk _ (tests d).dataLaw
  let p := row d G A
  let l := [("t", tree), ("d", param)]
  let v : Term _ (p.scope l).ctx param := .var (0 : Fin 3)
  let u : Term _ (Pattern.Locals.ctx l) tree := .var (0 : Fin 2)
  let b := p.feed u (p.close l v)
  .lam (.lam (Pattern.branch D (p.test D u) b (Pattern.branch D (.bool true) (.var 1) b)))

private theorem hit (l : Pattern.Locals 1) (ρ : @Env _ _ d.development.world.types δ l.ctx) :
    letI := d.development.world.types
    (row d G A).Matches δ (source G A δ x) l ρ (ρ.push (a := param) x) := by
  let _ := d.development.world.types
  let t := sourceTip G δ x
  let g := sourceGT A
  let k := sourceLink G A δ x
  let b := sourceBud G δ
  let σ := ρ.push (a := param) x
  unfold row
  refine ⟨(t, [k, b]), ?_, ?_⟩
  · erw [Pattern.Shape.rel, Datatype.Group.useOp, Term.value, Pattern.Includes.eval]
    rfl
  erw [Pattern.Pat.matches_pair]
  refine ⟨ρ, rfl, ?_⟩
  unfold Pattern.Pat.sequence
  erw [Pattern.Pat.matches_cons]
  refine ⟨k, [b], rfl, σ, ⟨(g, t), ?_, ?_⟩, ?_⟩
  · erw [Pattern.Shape.rel, Datatype.Group.useOp, Term.value, Pattern.Includes.eval]
    rfl
  · erw [Pattern.Pat.matches_pair]
    refine ⟨ρ, ?_, ⟨x, ?_, rfl⟩⟩
    · erw [Pattern.Constant.matches]
      refine ⟨?_, rfl⟩
      simp only [Datatype.Group.constant, Datatype.Group.useOp, Term.value]
      erw [Pattern.Includes.eval]
      rfl
    · erw [Pattern.Shape.rel, Datatype.Group.useOp, Term.value, Pattern.Includes.eval]
      rfl
  erw [Pattern.Pat.matches_cons]
  refine ⟨b, [], rfl, σ, ?_, ⟨[], ⟨rfl, rfl⟩, rfl⟩⟩
  erw [Pattern.Constant.matches]
  refine ⟨?_, rfl⟩
  simp only [Datatype.Group.constant, Datatype.Group.useOp, Term.value]
  erw [Pattern.Includes.eval]
  rfl

private theorem branch_hit {L : TypeModel} {F : Fragment} {M : @Model L F} {r : Ty 1}
    (D : Pattern.Includes M Data.model) {Γ : Ctx 1 2} (t : Term F Γ .bool) (a b : Term F Γ r)
    (ρ : Env δ Γ) (h : t.eval M δ ρ = true) :
    (Pattern.branch D t a b).eval M δ ρ = a.eval M δ ρ := by
  simp only [Pattern.branch, Term.eval, Pattern.Includes.eval, Data.eval_cond, h, ite_true]

private theorem pick_hit (y : (δ 0).carrier) :
    letI := d.development.world.types
    (pick d G A).value d.development.world.runtime δ y (source G A δ x) = x := by
  let _ := d.development.world.types
  let w := d.development.world
  let p := row d G A
  let l := [("t", tree), ("d", param)]
  let u : Term w.frag (Pattern.Locals.ctx l) tree := .var (0 : Fin 2)
  let v : Term w.frag (p.scope l).ctx param := .var (0 : Fin 3)
  let D := Pattern.Includes.mk _ (tests d).dataLaw
  let ρ₀ : Env δ (Fin.elim0 : Ctx 1 0) := fun i => i.elim0
  let ρ := (ρ₀.push (a := param) y).push (a := tree) (source G A δ x)
  let b := p.feed u (p.close l v)
  have ok := hit d δ x G A l ρ
  have yes := (Pattern.Pat.test_iff D δ p u ρ (l := l) ρ).mpr ⟨_, ok⟩
  have val := Pattern.Pat.eval_feed δ p u v ρ _ ok
  exact (branch_hit δ D (p.test D u) b (Pattern.branch D (.bool true) (.var 1) b) ρ yes).trans val

end

/-- Resolve the qualified key before unfolding any definitions. -/
private def matchBody (k : Key) {s : Scheme} (t : Body d.development.world.frag s) :
    let w := d.development.world
    letI := w.types
    Option {z : Named w k s // ∀ δ, w.runtime _ z.val δ = t.value w.runtime δ} := do
  let z ← named d k s
  let w := d.development.world
  let rhs := unfoldTerm d.development.files.extension primitivesOnly t
  let v ← Directives.Linker.compareBodiesWith w.symbolEq (Tuple.unfolded d z.val) rhs
  letI := w.types
  return ⟨z, fun δ => ((Tuple.unfold_value d z.val δ).symm.trans (congrFun (v.down _ w.runtime) δ)).trans
    (unfold_eval _ (Development.adaptedModel d.development).property _ _ δ _)⟩

private abbrev Γ : Ctx 1 2 := fun _ => param

private def lhs (p : w.frag.Const pickTy) (r : w.frag.Const tip) : Term w.frag Γ param :=
  .app (.app (.global ⟨_, p, Ty.param⟩) (.var 1)) (.app (.global ⟨_, r, Ty.param⟩) (.var 0))

private def twice (r : w.frag.Const tip) : Body w.frag twiceTy :=
  .lam (.app (.global ⟨_, r, fun _ => tree⟩) (.app (.global ⟨_, r, Ty.param⟩) (.var 0)))

private def reqAt (r : w.frag.Const tip) (j : Fin 2) : Term w.frag Γ tree :=
  .app (.global ⟨_, r, Ty.param⟩) (.var j)

private def nested (p : w.frag.Const pickTy) (r : w.frag.Const tip) (t : w.frag.Const twiceTy) :
    Term w.frag Γ tree :=
  .app (.app (.global ⟨_, p, fun _ => tree⟩) (reqAt r 1)) (.app (.global ⟨_, t, Ty.param⟩) (.var 0))

/-- The native tree shape and both open equations over the final imported signature. -/
private structure Verified (w : World) where
  p : Named w ["Client", "pick"] pickTy
  r : Named w ["Client", "request"] tip
  t : Named w ["Client", "twice"] twiceTy
  native : ∃ (old : List TypeCtor) (ok : orderHead ∈ old) (prior : List TypeCtor)
      (E : Variant.Exported w (schema ok)) (O : Variant.Exported w (Basic.Order.schema prior)),
    ∀ (δ : TyEnv 1) (V : (H old).Atom → Type) (e : ∀ a, (H old).values w.types anchor δ a ≃ V a) x,
      coordinates E.layout e (.member 0) (w.runtime _ r.val δ x) =
        request (ok := ok) (e label x) (orderMap O δ e .gt)
  proof : family.holds (Development.runtime w) (comparison (lhs p.val r.val) (.var 0))
  nestedProof : family.holds (Development.runtime w) (comparison (nested p.val r.val t.val) (reqAt r.val 0))

private def verify? : Option (Verified d.development.world) := do
  let O ← Variant.exports? d Basic.Order.schema
  let f ← d.prepared.groups.families.find? (fun f => f.schema.header.modulePath == ["Grove"])
  let old := f.schema.header.old
  if ok : orderHead ∈ old then
    let g ← simultaneous? d (fun _ => schema ok)
    let G := g.property
    let C := Constructors.mk (← named d _ tip) (← named d _ fork) (← named d _ bud) (← named d _ linkTy)
      (← named d _ ⟨0, order⟩)
    let p ← matchBody d ["Client", "pick"] (pick d G O.property)
    let r ← matchBody d ["Client", "request"] (template C)
    let t ← matchBody d ["Client", "twice"] (twice r.val.val)
    let w := d.development.world
    letI := w.types
    have req := fun δ x => (congrFun (r.property δ) x).trans (request_eq C G O.property δ x (Tuple.hasRules d))
    let native := fun δ (V : (H old).Atom → Type) (e : ∀ a, (H old).values w.types anchor δ a ≃ V a) x =>
      (congrArg (coordinates G.layout e (.member 0)) (req δ x)).trans (shape G O.property δ x e)
    have law : ∀ δ y x, w.runtime _ p.val.val δ y (w.runtime _ r.val.val δ x) = x := by
      intro δ y x
      erw [p.property δ, req δ x]
      exact pick_hit d δ x G O.property y
    return ⟨p.val, r.val, t.val, ⟨old, ok, O.val, G, O.property, native⟩,
      (comparison_iff _ _ _).mpr (fun δ ρ => law δ (ρ 1) (ρ 0)),
      (comparison_iff _ _ _).mpr (by
        intro δ ρ
        let θ : TyEnv 1 := fun _ => tree.denote δ
        change w.runtime _ p.val.val θ (w.runtime _ r.val.val δ (ρ 1))
          (w.runtime _ t.val.val δ (ρ 0)) = w.runtime _ r.val.val δ (ρ 0)
        erw [t.property δ]; exact law θ _ _)⟩
  else none

run_elab do
  for ax in ← Lean.collectAxioms ``verify? do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unapproved axiom {ax}"

public def main (args : List String) : IO Unit := do
  let [dir, fixture] := args | throw (IO.userError "expected library and fixture directories")
  let read := fun (root file : String) => IO.FS.readFile (System.FilePath.mk root / file)
  let base : Sources := [("bool.lem", ← read dir "bool.lem"), ("basic_classes.lem", ← read dir "basic_classes.lem")]
  let grove ← read fixture "grove.lem"
  let client ← read fixture "client.lem"
  let check := fun (g c : String) (want : Bool) (test : String) => do
    let ss := base ++ [("grove.lem", g), ("client.lem", c)]
    match Standard.linkSources .isabelle ss (some Tests.Numbers.predicates) with
    | .error e => throw (IO.userError s!"{test} did not link: {e.message}")
    | .ok d =>
      unless (verify? d).isSome == want do throw (IO.userError s!"unexpected result for {test}")
      IO.println s!"{test} linked, certificate = {want}"
  check grove client true "original"
  check grove (client.replace "GT (Tip x)" "EQ (Tip x)") false "different tag"
  check grove (client.replace "Link GT (Tip v); Bud" "Bud; Link GT (Tip v)") false "different pattern"
  check (grove.replace "Fork of (tree 'a * list (branch 'a))" "Fork of tree 'a * list (branch 'a)")
    ((client.replace "Fork (Tip x, [Link GT (Tip x); Bud])" "Fork (Tip x) [Link GT (Tip x); Bud]").replace
      "Fork (_, [Link GT (Tip v); Bud])" "Fork _ [Link GT (Tip v); Bud]") false "curried Fork"
