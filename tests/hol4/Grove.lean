module

import tests.lem.library.numbers.Logical
meta import tests.lem.library.numbers.Logical
import Silmaril.Logic.HOL4.FromLem.Datatype.Generated.Linked.Thms
meta import Silmaril.Logic.HOL4.FromLem.Datatype.Generated.Linked.Thms
import Silmaril.Logic.HOL4.FromLem.Basic.Lowering.Domains.Defs
meta import Silmaril.Logic.HOL4.FromLem.Basic.Lowering.Domains.Defs
import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Order.Defs
meta import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Order.Defs
import Silmaril.Logic.HOL4.FromLem.Family.Definition
meta import Lean.Util.CollectAxioms

/-! Compare the shared Grove fixture with the qualified schemes from
HOL4. Only syntax is executed. Constructor and client equations refer
to the final world, at every parameter assignment. -/

open Silmaril.Logic Lem Core Elaboration
open Datatype.Adapter (anchor)
open HOL4.FromLem.Datatype (make make_eq Implements)
open HOL4.FromLem.Datatype.Generated
open Standard.VerifiedTargets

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
private abbrev pickTy : Scheme := ⟨1, .arr param (.arr tree param)⟩
private abbrev twiceTy : Scheme := ⟨1, .arr param (tree.subst (fun _ => tree))⟩

private abbrev keys := ["Tip", "Fork", "Bud", "Link"]
private def routes : HOL4.FromLem.Mapping.Plan :=
  ⟨keys.map (fun x => ⟨["Grove", x], ⟨"grove", x⟩, .generated⟩), by decide⟩

-- All constructor and client types are checked against the displayed scheme
-- before looking up names. The three pinned names suffice. As with the
-- predicate supply, the ambient mathematical vocabulary is never evaluated.
private noncomputable def ambient :=
  Classical.choose (HOL4.FromLem.exists_library_fresh 0)

private noncomputable def base :=
  Classical.choose (Classical.choose_spec (HOL4.FromLem.exists_library_fresh 0))

private theorem fresh (q : HOL4.QName) (h : q.thy ∉ ["LemTypes", "LemParameters", "num", "list", "pair"]) :
    ambient q = none :=
  (Classical.choose_spec (Classical.choose_spec (HOL4.FromLem.exists_library_fresh 0))).2.2 q h

@[extern "hol4_test_no_nominal_name"]
private def key (x : HOL4.FromLem.Nominal) : HOL4.QName := base.name x

@[extern "hol4_test_no_nominal_arity"]
private def ops (q : HOL4.QName) := ambient q

private def lib : HOL4.FromLem.Library ops :=
  ⟨base.num, base.list, base.prod, key, base.arity, base.external⟩

private def orderPin : lib.Pin :=
  ⟨⟨orderHead, anchor⟩, ⟨"ternaryComparisons", "ordering"⟩,
    by decide, by decide, by decide, by decide, fresh _ (by decide)⟩

private def treePin : orderPin.library.Pin :=
  ⟨⟨(H []).head 0, anchor⟩, ⟨"grove", "tree"⟩,
    by decide, by decide, by decide, by decide, fresh _ (by decide)⟩

private def branchPin : treePin.library.Pin :=
  ⟨⟨(H []).head 1, anchor⟩, ⟨"grove", "branch"⟩,
    by decide, by decide, by decide, by decide, fresh _ (by decide)⟩

private def B := branchPin.library

private theorem separated : B.Separated :=
  branchPin.separated (treePin.separated (orderPin.separated
    (Classical.choose_spec (Classical.choose_spec (HOL4.FromLem.exists_library_fresh 0))).1))

variable {ss : Sources} (d : Standard.Linked .hol ss)
private abbrev Declarations := Published d (schema ok) B "grove" [orderPin.target] routes (.empty _)

private structure Constructors (w : World) where
  tip : Emitted.Ctor w (schema ok) 0 (0 : Fin 2) "Tip"
  fork : Emitted.Ctor w (schema ok) 0 (1 : Fin 2) "Fork"
  bud : Emitted.Ctor w (schema ok) 1 (0 : Fin 2) "Bud"
  link : Emitted.Ctor w (schema ok) 1 (1 : Fin 2) "Link"
  order : Emitted.Order.Inputs w

variable {ok} {w : World} (C : Constructors ok w)

private def template : Body w.frag tip :=
  let Γ := (show Ctx 1 0 from Fin.elim0).push param
  let leaf : Term w.frag Γ tree := .app (.global ⟨_, C.tip.val, Ty.param⟩) (.var 0)
  let cell : Term w.frag Γ branch :=
    .app (.app (.global ⟨_, C.link.val, Ty.param⟩) (.global ⟨_, (C.order.ctor .gt).val, fun _ => .bool⟩)) leaf
  let last : Term w.frag Γ branch := .global ⟨_, C.bud.val, Ty.param⟩
  let cons := (Lists.cons (Γ := Γ) branch).map w.lists
  let nil := (Lists.nil (Γ := Γ) branch).map w.lists
  let xs := (cons.app cell).app ((cons.app last).app nil)
  let payload := (((Data.pair tree (.list branch)).map w.data).app leaf).app xs
  .lam (.app (.global ⟨_, C.fork.val, Ty.param⟩) payload)

private def twice (r : w.frag.Const tip) : Body w.frag twiceTy :=
  .lam (.app (.global ⟨_, r, fun _ => tree⟩) (.app (.global ⟨_, r, Ty.param⟩) (.var 0)))

private structure Source (n : String) (s : Scheme) extends Shallow.Value d.development ["Client", n] s where
  canonical : key = ["Client", n]
  qualified : HOL4.FromLem.Basic.Lowering.Comparator.generated? d key = some ⟨"client", n⟩

private def body? (n : String) {s : Scheme} (t : Body d.development.world.frag s) :
    letI := d.development.world.types
    Option {z : Source d n s // ∀ δ, d.development.world.runtime _ z.symbol δ =
      t.value d.development.world.runtime δ} := do
  let z ← Shallow.value? d.development ["Client", n] s
  if h : z.key = ["Client", n] ∧
      HOL4.FromLem.Basic.Lowering.Comparator.generated? d z.key = some ⟨"client", n⟩ then
    let w := d.development.world
    let e := d.development.files.extension
    let v ← Directives.Linker.compareBodiesWith w.symbolEq
      (unfoldTerm e primitivesOnly (Indreln.Binders.global z.symbol)) (unfoldTerm e primitivesOnly t)
    letI := w.types
    have adm := (Development.adaptedModel d.development).property
    return ⟨⟨z, h.1, h.2⟩, fun δ => by
      have eq := congrFun (v.down _ w.runtime) δ
      erw [Term.value, unfold_eval e adm, Term.value, unfold_eval e adm] at eq
      exact (eq_of_heq ((Ref.mk s z.symbol Ty.param).eval_term s.body.subst_id w.runtime δ _)).symm.trans eq⟩
  else none

private def tests : Pattern.Linker.Imports d.development.world.frame :=
  let p := d.prepared
  let owner := (Component.right (a := p.viewRules) (b := Pattern.Linker.rulesWith p.patterns .hol p.types) rfl).trans
    (p.casePart (p.syntaxPart p.expressionPart))
  Pattern.Linker.imports owner d.development.files.extension.rules_eq d.development.files.extension.types_eq

variable (g : Declarations ok d) (c : Constructors ok d.development.world)

/-- Use the compiler's own pattern views and first-row bindings. -/
private def row : letI := d.development.world.types
    Pattern.Pat d.development.world.runtime tree :=
  letI := d.development.world.types
  let lib := tests d
  let D := Pattern.Includes.mk _ lib.dataLaw
  let I := g.operations
  let tip := Datatype.Group.view I anchor 0 (0 : Fin 2) Ty.param (Nat.succ_ne_zero _)
  let fork := Datatype.Group.view I anchor 0 (1 : Fin 2) Ty.param (Nat.succ_ne_zero _)
  let link := Datatype.Group.view I anchor 1 (1 : Fin 2) Ty.param (Nat.succ_ne_zero _)
  let bud := Datatype.Group.constant I anchor 1 (0 : Fin 2) Ty.param rfl
  let gt : Pattern.Constant _ (order.subst (fun _ => .bool) : Ty 1) :=
    Datatype.Group.constant c.order.ops anchor (0 : Fin 1) (2 : Fin 3) (fun _ => .bool) rfl
  let cell := Pattern.Pat.via link (.pair D gt.pat (.via tip (.bind "v")))
  .via fork (.pair D .wild (.sequence D lib.tests [cell, bud.pat]))

private def pick : Body d.development.world.frag pickTy :=
  letI := d.development.world.types
  let D := Pattern.Includes.mk _ (tests d).dataLaw
  let p := row d g c
  let l := [("t", tree), ("d", param)]
  let v : Term _ (p.scope l).ctx param := .var (0 : Fin 3)
  let u : Term _ (Pattern.Locals.ctx l) tree := .var (0 : Fin 2)
  let b := p.feed u (p.close l v)
  .lam (.lam (Pattern.branch D (p.test D u) b (Pattern.branch D (.bool true) (.var 1) b)))

private def fields : List (List String) :=
  let ctor := fun i j =>
    let r := g.intro.bindings i j
    [r.route.target.thy, r.route.target.name] ++
      HOL4.FromLem.Basic.Lowering.Domains.typeFields (HOL4.FromLem.ty B ((group ok).ctorTy anchor i j))
  let client := fun name (s : Scheme) =>
    ["client", name] ++ HOL4.FromLem.Basic.Lowering.Domains.typeFields (HOL4.FromLem.ty B s.body)
  [ctor 0 (0 : Fin 2), ctor 0 (1 : Fin 2), ctor 1 (0 : Fin 2), ctor 1 (1 : Fin 2),
   client "request" tip, client "pick" pickTy, client "twice" twiceTy]

open Directives.Linker.OrderingTokens in
/-- Require each active HOL ordering representation in its declaration scope. -/
private def sites : Bool :=
  let ks := d.development.files.jobs.filterMap fun
    | .install scope decl _ => ((propose .hol scope decl.val).bind Except.toOption).map Sigma.fst
    | _ => none
  (Directives.Linker.OrderingTokens.key :: [Ordering.lt, .eq, .gt].map constructorKey).all ks.contains

private structure Verified (xs : List (List String)) where
  old : List TypeCtor
  valid : orderHead ∈ old
  ordering : sites d
  published : Declarations valid d
  read : fields d published = xs
  ctors : Constructors valid d.development.world
  request : Source d "request" tip
  select : Source d "pick" pickTy
  nested : Source d "twice" twiceTy
  requestBody : letI := d.development.world.types
    ∀ δ, d.development.world.runtime _ request.symbol δ = (template ctors).value d.development.world.runtime δ
  pickBody : letI := d.development.world.types
    ∀ δ, d.development.world.runtime _ select.symbol δ = (pick d published ctors).value d.development.world.runtime δ
  twiceBody : letI := d.development.world.types
    ∀ δ, d.development.world.runtime _ nested.symbol δ = (twice request.symbol).value d.development.world.runtime δ

private def verify? (xs : List (List String)) : Option (Verified d xs) := do
  let f ← d.prepared.groups.families.find? (fun f => f.schema.header.modulePath == ["Grove"])
  let old := f.schema.header.old
  if ok : orderHead ∈ old then
    let g ← published? d (schema ok) B "grove" [orderPin.target] routes (.empty _)
    if eq : sites d ∧ fields d g = xs then
      let c : Constructors ok d.development.world := ⟨← Emitted.ctor? d _ _ _ _, ← Emitted.ctor? d _ _ _ _,
        ← Emitted.ctor? d _ _ _ _, ← Emitted.ctor? d _ _ _ _, ← Emitted.Order.inputs? d⟩
      let r ← body? d "request" (template c)
      let p ← body? d "pick" (pick d g c)
      let t ← body? d "twice" (twice r.val.symbol)
      return ⟨old, ok, eq.1, g, eq.2, c, r.val, p.val, t.val, r.property, p.property, t.property⟩
    else none
  else none

section Laws

variable {d} {xs : List (List String)} (v : Verified d xs) (δ : TyEnv 1)

private abbrev leaf (x : (δ 0).carrier) :=
  v.published.exported.layout.make anchor δ 0 (0 : Fin 2) (fun _ => x)

private abbrev greater :=
  v.ctors.order.exported.layout.make anchor (fun _ => ⟨Bool, false⟩) (0 : Fin 1) (2 : Fin 3) (fun j : Fin 0 => j.elim0)

private theorem greater_gt : v.ctors.order.view (greater v) = .up .gt :=
  ToIsabelle.Basic.Order.make _ _ _ _ _

private abbrev cell (x : (δ 0).carrier) :=
  letI := d.development.world.types
  v.published.exported.layout.make anchor δ 1 (1 : Fin 2)
    (Datatype.Payload.decode δ _ (greater v, leaf v δ x))

private abbrev last :=
  v.published.exported.layout.make anchor δ 1 (0 : Fin 2) (fun j : Fin 0 => j.elim0)

private def payload (x : (δ 0).carrier) := (leaf v δ x, [cell v δ x, last v δ])

/-- Shape at every assignment, using the two actual published groups. -/
private theorem request_shape (x : (δ 0).carrier) :
    d.development.world.runtime _ v.request.symbol δ x =
      v.published.exported.layout.make anchor δ 0 (1 : Fin 2) (fun _ => payload v δ x) := by
  let w := d.development.world
  let _ := w.types
  let C := v.ctors
  let E := v.published.exported
  have rules : w.rules.isSome := by rw [d.development.files.extension.rules_eq]; rfl
  have et : w.runtime _ C.tip.val δ x = leaf v δ x :=
    E.atSymbol rfl rfl C.tip.property δ (fun _ => x)
  have eb : w.runtime _ C.bud.val δ = last v δ :=
    E.atSymbol rfl rfl C.bud.property δ (fun j : Fin 0 => j.elim0)
  have eg : w.runtime _ (C.order.ctor .gt).val (fun _ => ⟨Bool, false⟩) = greater v :=
    C.order.exported.atSymbol (i := (0 : Fin 1)) (c := (2 : Fin 3)) (x := "GT") rfl rfl (C.order.ctor .gt).property _ (fun j : Fin 0 => j.elim0)
  have ek : w.runtime _ C.link.val δ (greater v) (leaf v δ x) = cell v δ x :=
    E.atSymbol rfl rfl C.link.property δ (Datatype.Payload.decode δ _ (greater v, leaf v δ x))
  rw [v.requestBody]
  simp only [template, Term.value, Term.eval, Term.eval_map, d.development.world.listsLaw rules, Lists.eval_cons, Lists.eval_nil]
  erw [Term.eval_map, w.dataLaw rules, Data.eval_pair]
  change w.runtime _ C.fork.val δ
    (w.runtime _ C.tip.val δ x,
     [w.runtime _ C.link.val δ (w.runtime _ (C.order.ctor .gt).val (fun _ => ⟨Bool, false⟩))
        (w.runtime _ C.tip.val δ x), w.runtime _ C.bud.val δ]) = _
  rw [et, eg, ek, eb]
  exact E.atSymbol rfl rfl C.fork.property δ (fun _ => payload v δ x)

open HOL4.FromLem.Datatype.Recursion in
/-- HOL4's original payload and the mapped child results at a linked call. -/
private theorem request_rec (N : HOL4.Model v.published.intro.target)
    (std : @HOL4.FromLem.Standard _ d.development.world.types B N.families)
    (σ : Fin 1 → HOL4.Ty branchPin.ops 0)
    (ok : Implements v.published.intro.bindings v.published.exported.layout N σ)
    (R : (H v.old).Index → Type) :
    letI := d.development.world.types
    let θ := HOL4.FromLem.params N.families σ
    ∀ (s : Step (H := H v.old) (I := d.development.world.types) anchor θ (group v.valid) R) (x : (θ 0).carrier),
      let f := recursor (H := H v.old) anchor θ v.published.exported.layout s
      let p := payload v θ x
      let tip := s 0 (0 : Fin 2) (fun _ => x) (fun _ => x)
      let args := Datatype.Payload.decode θ ((group v.valid).args anchor 1 (1 : Fin 2)) (greater v, leaf v θ x)
      let link := s 1 (1 : Fin 2) args (Fin.cons (greater v) (Fin.cons tip (fun j => j.elim0)))
      let bud := s 1 (0 : Fin 2) (fun j : Fin 0 => j.elim0) (fun j : Fin 0 => j.elim0)
      f 0 (d.development.world.runtime _ v.request.symbol θ x) =
        s 0 (1 : Fin 2) (fun _ => p) (fun _ => (tip, [link, bud])) := by
  let _ := d.development.world.types
  intro θ s x f p tip args link bud
  have law := recursor_clauses v.published.intro.bindings N std σ _ ok s
  simp only [Clauses, make_eq v.published.intro.bindings _ N std σ ok] at law
  have t : f 0 (leaf v θ x) = tip := law 0 (0 : Fin 2) (fun _ => x)
  have b : f 1 (last v θ) = bud := by
    refine (law 1 (0 : Fin 2) (fun j : Fin 0 => j.elim0)).trans (congrArg _ ?_)
    exact funext fun j : Fin 0 => j.elim0
  have k : f 1 (cell v θ x) = link := by
    refine (law 1 (1 : Fin 2) args).trans (congrArg _ ?_)
    funext j
    rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) j with rfl | rfl
    · rfl
    · exact t
  erw [request_shape]
  refine (law 0 (1 : Fin 2) (fun _ => p)).trans (congrArg _ ?_)
  change (fun _ => (f 0 (leaf v θ x), [f 1 (cell v θ x), f 1 (last v θ)])) = _
  rw [t, k, b]
  rfl

private theorem hit (x : (δ 0).carrier) (l : Pattern.Locals 1)
    (ρ : @Env _ _ d.development.world.types δ l.ctx) :
    letI := d.development.world.types
    (row d v.published v.ctors).Matches δ (d.development.world.runtime _ v.request.symbol δ x)
      l ρ (ρ.push (a := param) x) := by
  let _ := d.development.world.types
  rw [request_shape]
  unfold row
  let t := leaf v δ x
  let k := cell v δ x
  let b := last v δ
  let σ := ρ.push (a := param) x
  refine ⟨(t, [k, b]), ?_, ?_⟩
  · erw [Pattern.Shape.rel, Datatype.Group.useOp, Term.value, Pattern.Includes.eval]; rfl
  erw [Pattern.Pat.matches_pair]
  refine ⟨ρ, rfl, ?_⟩
  unfold Pattern.Pat.sequence
  erw [Pattern.Pat.matches_cons]
  refine ⟨k, [b], rfl, σ, ⟨(greater v, t), ?_, ?_⟩, ?_⟩
  · erw [Pattern.Shape.rel, Datatype.Group.useOp, Term.value, Pattern.Includes.eval]; rfl
  · erw [Pattern.Pat.matches_pair]
    refine ⟨ρ, ?_, ⟨x, ?_, rfl⟩⟩
    · erw [Pattern.Constant.matches]
      refine ⟨?_, rfl⟩
      simp only [Datatype.Group.constant, Datatype.Group.useOp, Term.value]; erw [Pattern.Includes.eval]; rfl
    · erw [Pattern.Shape.rel, Datatype.Group.useOp, Term.value, Pattern.Includes.eval]; rfl
  erw [Pattern.Pat.matches_cons]
  refine ⟨b, [], rfl, σ, ?_, ⟨[], ⟨rfl, rfl⟩, rfl⟩⟩
  erw [Pattern.Constant.matches]
  refine ⟨?_, rfl⟩
  simp only [Datatype.Group.constant, Datatype.Group.useOp, Term.value]; erw [Pattern.Includes.eval]; rfl

private theorem branch_eq {D : TypeModel} {F : Fragment} {M : @Model D F}
    (i : Pattern.Includes M Data.model) {Γ : Ctx 1 2} {a : Ty 1}
    (t : Term F Γ .bool) (x y : Term F Γ a) (ρ : Env δ Γ) :
    (Pattern.branch i t x y).eval M δ ρ = if (show Bool from t.eval M δ ρ) then x.eval M δ ρ else y.eval M δ ρ := by
  simp only [Pattern.branch, Term.eval, Pattern.Includes.eval]
  erw [Data.eval_cond]

private theorem pick_request (y x : (δ 0).carrier) :
    d.development.world.runtime _ v.select.symbol δ y (d.development.world.runtime _ v.request.symbol δ x) = x := by
  let _ := d.development.world.types
  let D := Pattern.Includes.mk _ (tests d).dataLaw
  let pat := row d v.published v.ctors
  let l := [("t", tree), ("d", param)]
  let u : Term d.development.world.frag (Pattern.Locals.ctx l) tree := .var (0 : Fin 2)
  let z : Term d.development.world.frag (pat.scope l).ctx param := .var (0 : Fin 3)
  let b := pat.feed u (pat.close l z)
  let ρ₀ : Env δ (Fin.elim0 : Ctx 1 0) := fun i => i.elim0
  let ρ := (ρ₀.push (a := param) y).push (a := tree) (d.development.world.runtime _ v.request.symbol δ x)
  have matchRow := hit v δ x l ρ
  have yes := (Pattern.Pat.test_iff D δ pat u ρ (l := l) ρ).mpr ⟨_, matchRow⟩
  rw [v.pickBody]
  change (Pattern.branch D (pat.test D u) b (Pattern.branch D (.bool true) (.var 1) b)).eval
    d.development.world.runtime δ ρ = x
  erw [branch_eq, yes]
  exact Pattern.Pat.eval_feed δ pat u z ρ _ matchRow

private theorem pick_twice (y x : (δ 0).carrier) :
    letI := d.development.world.types
    let r := d.development.world.runtime _ v.request.symbol δ
    d.development.world.runtime _ v.select.symbol (fun _ => tree.denote δ) (r y)
      (d.development.world.runtime _ v.nested.symbol δ x) = r x := by
  let _ := d.development.world.types
  intro r
  rw [v.twiceBody]
  exact pick_request v (fun _ => tree.denote δ) (r y) (r x)

/-- The table has two instances of the same linked selector. -/
private def roundTrip : Term d.development.world.frag Fin.elim0 (.arr param (.arr param param)) :=
  let Γ := ((show Ctx 1 0 from Fin.elim0).push param).push param
  let inner : Term d.development.world.frag Γ tree :=
    .app (.app (.global ⟨_, v.select.symbol, fun _ => tree⟩)
      (.app (.global ⟨_, v.request.symbol, Ty.param⟩) (.var 1)))
      (.app (.global ⟨_, v.nested.symbol, Ty.param⟩) (.var 0))
  .lam (.lam (.app (.app (.global ⟨_, v.select.symbol, Ty.param⟩) (.var 1)) inner))

open HOL4.FromLem.Family in
/-- Meaning of one new HOL4 definition, read back in the Lem carrier. -/
private theorem generated (V : Vocabulary 1) :
    letI := d.development.world.types
    HOL4.FromLem.Family.read V (roundTrip v) "roundTrip" d.development.world.runtime δ = fun _ x => x := by
  let _ := d.development.world.types
  rw [read_eq]
  funext y x
  exact (congrArg (d.development.world.runtime _ v.select.symbol δ y) (pick_twice v δ y x)).trans
    (pick_request v δ y x)

private theorem inhabited :
    ∃ N : HOL4.Model v.published.intro.target,
      @HOL4.FromLem.Standard _ d.development.world.types B N.families ∧
      ∀ σ, Implements v.published.intro.bindings v.published.exported.layout N σ := by
  obtain ⟨F, std⟩ := HOL4.FromLem.realize_types separated d.development.world.types
  obtain ⟨N, e, imp, _⟩ := v.published.expands (HOL4.Model.empty F) std
  have eq : N.families = F := congrArg HOL4.Model.families e
  exact ⟨N, eq.symm ▸ std, imp⟩

end Laws

run_elab do
  for n in [``verify?, ``greater_gt, ``inhabited, ``request_rec, ``generated] do
    for ax in ← Lean.collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {n}"

public def main (args : List String) : IO Unit := do
  let [dir, fixture] := args | throw (IO.userError "expected library and fixture directories")
  let read := fun (root file : String) => IO.FS.readFile (System.FilePath.mk root / file)
  let bools ← read dir "bool.lem"
  let classes ← read dir "basic_classes.lem"
  let grove ← read fixture "grove.lem"
  let client ← read fixture "client.lem"
  let native := ((← read fixture "grove.fields").trimAscii.toString.splitOn "\n").map (·.splitOn " ")
  let run := fun (basic g c : String) (want : Bool) (label : String) => do
    let ss := [("bool.lem", bools), ("basic_classes.lem", basic), ("grove.lem", g), ("client.lem", c)]
    match Standard.linkSources .hol ss (some Tests.Numbers.predicates) with
    | .error e => throw (IO.userError s!"{label} did not link: {e.message}")
    | .ok d =>
      unless (verify? d native).isSome == want do throw (IO.userError s!"unexpected result for {label}")
      if want then
        if (verify? d native.reverse).isSome then throw (IO.userError "accepted reversed native rows")
      IO.println s!"{label} linked, certificate = {want}"
  let check := run classes
  check grove client true "original"
  run (classes.replace "declare hol target_rep function GT = `GREATER`" "") grove client false "absent GT mapping"
  check grove (client.replace "GT (Tip x)" "EQ (Tip x)") false "different tag"
  check grove (client.replace "Link GT (Tip v); Bud" "Bud; Link GT (Tip v)") false "different pattern"
  check (grove ++ "\ndeclare {hol} rename function Bud = Flower") client false "renamed constructor"
  check (grove ++ "\ndeclare hol target_rep type branch 'a = branch 'a") client false "type with a representation"
  check (grove.replace "Fork of (tree 'a * list (branch 'a))" "Fork of tree 'a * list (branch 'a)")
    ((client.replace "Fork (Tip x, [Link GT (Tip x); Bud])" "Fork (Tip x) [Link GT (Tip x); Bud]").replace
      "Fork (_, [Link GT (Tip v); Bud])" "Fork _ [Link GT (Tip v); Bud]") false "curried Fork"
