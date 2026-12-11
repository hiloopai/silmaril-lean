module

import Silmaril.Logic.Lem.Reconstruction.Language.Groups.Rigid.Imports
import Silmaril.Logic.Lem.Reconstruction.Language.Install
import Silmaril.Logic.Lem.Reconstruction.Language.Empty
import Silmaril.Logic.Lem.Reconstruction.Language.Qualified.Meaning
import all Silmaril.Logic.Lem.Reconstruction.Language.Groups.Emit
import all Silmaril.Logic.Lem.Indreln.Source.Adapter.Polymorphic.Thms
import all Silmaril.Logic.Lem.Shallow.Notation
meta import Lean.Util.CollectAxioms

/-! # A closed witness and a checker that reads the original class method -/

namespace Silmaril.Logic.Lem.Reconstruction.Language.Groups.Relations.Rigid.CheckerTests
open Core Elaboration Indreln.Source.Adapter
open scoped Shallow
noncomputable section

private def input := lem_files% ["probe.lem" =>
"open import Maybe
class (C 'a) val start : 'a end
indreln [R : forall 'a. C 'a => 'a -> bool witness type tree; check verify;]
Step : forall. true ==> R start
"]

private abbrev file := input.val[0]'(by decide)
private abbrev imp := file.decls[0]'(by decide)
private abbrev tc := file.decls[1]'(by decide)
private abbrev decl := file.decls[2]'(by decide)
private abbrev methods := match tc.val with | .classDef _ _ _ fs => fs | _ => []
private abbrev ms := match decl.val with | .relations _ ms _ => ms | _ => []
private abbrev rs := match decl.val with | .relations _ _ rs => rs | _ => []
private abbrev A : Ty 1 := .param 0
private abbrev c : Classes.Class := ⟨["Probe", "C"], [("start", A)], false⟩
private abbrev selection (t : Surface.Target) : Selection := ⟨t, some {}⟩
/-- A preceding interface supplies the nominal type and both constructors. -/
private abbrev nothing : Scheme := ⟨1, maybeTy A⟩
private abbrev just : Scheme := ⟨1, .arr A (maybeTy A)⟩
private abbrev prior : Store := {values := [(["Maybe", "Nothing"], nothing), (["Maybe", "Just"], just)]}
private abbrev exported : Namespace := .table ["Maybe"]
  [("Nothing", ["Maybe", "Nothing"]), ("Just", ["Maybe", "Just"])] []
  {types := [("maybe", maybeHead)], constructors := [["Maybe", "Nothing"], ["Maybe", "Just"]]}
private abbrev reg : Registry := [("Maybe", {exports := exported, requires := []})]
private abbrev root := (selection .hol).scope reg file "Probe"
private abbrev home := root.useModules .openImport [exported]
private abbrev cp := Classes.Adapter.classNames home "C" methods
private abbrev s := home.install cp tc.val
private abbrev g := Qualified.add prior (.cls c [0])

private abbrev req : Requirements ["a"] 1 where
  needs _ := [⟨c, 0⟩]
  order := ⟨0, fun _ => Equiv.refl _, fun _ _ => rfl⟩
  nonempty := by decide

private abbrev sig : Indreln.Signature 1 1 := fun _ => ⟨1, fun _ => A⟩

private def group : Relations g s ms rs where
  nonempty := by decide
  distinct := by decide
  labels := by decide
  params := ["a"]
  rigid := by decide
  header := .qualified (Indreln.predicateTypes sig) req
  fresh i := by cases Fin.eq_zero i; exact ⟨rfl, rfl, by lem_rfl, rfl⟩
  fits i bad := by cases Fin.eq_zero i; contradiction
  typed i := by
    cases Fin.eq_zero i
    let q := (Classes.Source.signatureIn s.visible ((Qualified.inventory g).constraints s.visible) 256
      (ms.get (0 : Fin 1)).scheme).toOption.get (by lem_rfl)
    exact ⟨q, by lem_rfl, by lem_rfl⟩
  sig _ := sig
  predicate _ _ := rfl
  rule _ k := by
    cases Fin.eq_zero k
    exact ⟨Fin.elim0, by decide, fun i => i.elim0, (0 : Fin 1), rfl, rfl⟩
  covers _ i := by cases Fin.eq_zero i; exact ⟨(0 : Fin 1), rfl⟩

private abbrev ls := ["#dictionary:5:Probe1:C:0", "R"]
private abbrev Γ : Ctx 1 ls.length := (group.site ⟨(0 : Fin 1), none⟩ ()).ctx
private def start : Qualified.Head g 1 := .method c 0 (by lem_rfl) Ty.param
private def arg : Qualified.Argument g ls Γ [] (.type ⟨c, .param 0⟩) :=
  .ordinary (fun _ h => nomatch h) rfl ⟨.need ⟨c, 0⟩, .need _, by
    intro p hp; have h : p = ⟨c, 0⟩ := List.mem_singleton.mp hp; cases h; decide +kernel⟩

private abbrev plan : Plan decl := group.plan (sp := decl.span) (ts := .all)
private def trees : plan.Terms g s := by
  refine Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0))
  · exact fun _ => ⟨.bool, trivial⟩
  · exact fun _ => ⟨.form (.inr (.inr (Qualified.Form.call (ls := ls) (ps := ["a"]) start rfl
      (by lem_rfl) (.value (by lem_rfl)) (Fin.cons arg (fun i => i.elim0))))) (fun i => i.elim0),
      by intro i; exact i.elim0⟩

private abbrev tree : Ty 1 := named ["Probe"] "tree"
private abbrev verify := Ty.arr tree (maybeTy A)
private abbrev profile : Numeric.Class.Qualified :=
  ⟨⟨⟨["a"], []⟩, [], Numeric.Ty.ofCore .param verify⟩, [.ordinary ⟨c, 0⟩]⟩

private def gen : Checkers group where
  requests i := by cases Fin.eq_zero i; exact ⟨rfl, rfl⟩
  noModes i := by cases Fin.eq_zero i; rfl
  maybe := ⟨by lem_rfl, by lem_rfl, by lem_rfl⟩
  distinct := by decide +kernel
  fresh i := by cases Fin.eq_zero i; exact ⟨⟨rfl, rfl, by lem_rfl, rfl⟩, by lem_rfl⟩
  constructors k := by cases Fin.eq_zero k; exact ⟨⟨rfl, rfl, by lem_rfl, rfl⟩, by lem_rfl⟩
  types := by decide +kernel
  children _ := []
  calls _ k := by cases Fin.eq_zero k; exact .guard .bool
  arguments k e h := by
    cases Fin.eq_zero k
    cases h with
    | head => exact .ident (by decide)
    | tail _ h => cases h
  base := ()
  stable _ := rfl
  fixed k j := by cases Fin.eq_zero k; exact j.elim0
  unambiguous _ := List.nodup_singleton _
  body _ := profile.plain.scheme.body
  site _ i := by
    cases Fin.eq_zero i
    unfold Qualified.rigidSite checkerSite
    congr 1
    change (Numeric.Ty.ofCore .param verify).erase Fin.elim0 = verify
    rw [Numeric.Ty.erase_ofCore]; exact Ty.subst_id verify

private abbrev target (isa : Bool) : Surface.Target := if isa then .isabelle else .hol

private def classDecl (isa) : Installed (target isa) prior home tc cp g := by
  cases isa <;> exact ⟨Plan.empty _ rfl,
    .qualified (.cls c [] (.mk _ _ _ _ _ (.cons (.var 0) .nil) (by decide)) rfl
      (fun _ _ => ⟨rfl, rfl, rfl, rfl⟩)), fun i => i.elim0⟩

private def installed (isa) : Installed (target isa) g s decl gen.publication gen.publish :=
  ⟨plan, .rigidCheckers group gen (by cases isa <;> rfl), trees⟩

private abbrev outline : Outline :=
  ⟨"Probe", s.install gen.publication decl.val, [.install home tc cp, .install s decl gen.publication]⟩

private def supplier (isa) : FileTree (selection (target isa)) reg prior file outline gen.publish where
  boundary := ⟨by lem_rfl, by lem_rfl, by decide +kernel⟩
  block := .step (u := home) (xs := []) (ys := outline.jobs) imp
    (.modules (.cons (.child (by lem_rfl) (.here exported)) .nil)) .modules
    (.step (xs := [.install home tc cp]) (ys := [.install s decl gen.publication]) tc
      (.install rfl rfl rfl (by lem_rfl) rfl (by intro h; contradiction) rfl) (.install rfl rfl)
      (.step (xs := [.install s decl gen.publication]) (ys := []) decl
        (.install rfl (by cases isa <;> rfl) rfl (by lem_rfl) rfl (by intro h; contradiction) rfl)
        (.install (by cases isa <;> rfl) rfl) (.done (.done rfl rfl rfl))))
  trace := .cons (.install (classDecl isa)) (.cons (.install (installed isa)) (.nil _))

theorem whole (isa) :
    FileTyped (selection (target isa)) reg prior file outline gen.publish ∧ (supplier isa).erase = file :=
  ⟨fileTyped_iff.mpr ⟨supplier isa⟩, (supplier isa).erase_eq⟩
private abbrev D := Layouts.types []
private def plain (ty : Scheme) : Settings.Value D ty :=
  if eq : ty = just then eq.symm ▸ (fun _ x => some x : Settings.Value D just)
  else fun δ => (@Ty.denote _ D δ ty.body).point

private def before : Valuation D g where
  plain ty _ := plain ty
  qualified
    | _, .method a i _, δ => letI := D; fun (dict : Val δ (a.dict A)) =>
      (a.field_param i ▸ Classes.Dictionary.get δ dict i : Val δ (a.methods.get i).2)
    | ty, _, δ => (@Ty.denote _ D δ ty.body).point

private def initial : Valuation D prior where
  plain ty _ := plain ty
  qualified ty _ δ := (@Ty.denote _ D δ ty.body).point

private abbrev basis : Basis D :=
  {external := {tokens := (Inputs.unused D).tokens}, ops := (Inputs.unused D).ops}

private theorem methodsLaw (isa) : (classDecl isa).Means basis initial before := by
  refine ⟨⟨(fun _ _ _ _ => rfl), ?_⟩, ?_⟩
  · intro t a b e; cases e <;> contradiction
  · have ok : Qualified.Selectors c before.qualified :=
      fun i => by cases Fin.eq_zero i; exact ⟨by lem_rfl, fun _ _ => rfl⟩
    cases isa <;> exact ok

private theorem results : gen.maybe.Agrees before (Layouts.results []) := by
  intro a
  constructor
  · change plain nothing (fun _ => a) = _
    have ne : nothing ≠ just := by decide +kernel
    simp [plain, ne]; rfl
  · intro x
    change plain just (fun _ => a) x = _
    simp [plain]; rfl

private def value := Plan.denote (fun i ν => (trees i ν).val) basis.inputs before

private abbrev Dict (δ : TyEnv 1) := @Val _ D δ (c.dict A)
private abbrev point (δ : TyEnv 1) (d : Dict δ) : Assignment group D :=
  ⟨(), δ, Fin.cons d (fun i => i.elim0)⟩

/-! ## Agreement with the finite rules at an arbitrary dictionary -/

private def bs := ms.map fun m => {m with scheme := Classes.Source.withoutClasses m.scheme}

private abbrev selector : Scheme := ⟨1, A⟩
private abbrev Start := (a : HOL.Pointed) → a.carrier
private def select (T : TypeModel) (f : Start) : @Model T (single selector)
  | _, .fresh, δ => f (δ 0)

private def atStart (f : Start) : World :=
  (World.start (policy .hol) D).batch (F := single selector)
    (fun k => if k == ["Probe", "start"] then some ⟨selector, .fresh⟩ else none)
    (select D f) (fun [T : TypeModel] => select T f) [] (Single.symbolEq selector)

private abbrev ctx (f : Start) := Indreln.Source.context (environment s) (atStart f) s bs ["a"] sig
private abbrev row := rs.get (0 : Fin 1)
private abbrev localTy : Ctx 1 0 := Fin.elim0

private def guardCode (f : Start) :=
  ((Indreln.Source.preparePremise (ctx f) [] none 16 row.premise).bind
    (·.finish localTy)).toOption.get (by lem_rfl)

private def headCode (f : Start) :=
  ((Indreln.Source.prepareAtom (ctx f) [] none 16 row.relation.span row.relation.val row.args).bind
    (·.finish localTy)).toOption.get (by lem_rfl)

private def presentation (f : Start) : Linked (atStart f) s bs rs where
  ps := ["a"]
  rigid := by decide
  sig := sig
  headers i := by
    cases Fin.eq_zero i
    exact ⟨rfl, .arr (.var 0) (.bool rfl)⟩
  clauses _ := ⟨"Step", ⟨0, localTy⟩, .test (.bool true), ⟨(0 : Fin 1), (headCode f).val.args⟩⟩
  links k := by
    cases Fin.eq_zero k
    have g : (guardCode f).val = .test (.bool true) := by lem_rfl
    have h : (headCode f).val = ⟨(0 : Fin 1), (headCode f).val.args⟩ := by lem_rfl
    exact .mk (c := ctx f) (r := row) localTy
      (by unfold Indreln.Source.LocalScope; exact of_decide_eq_true (by lem_rfl))
      (fun i => i.elim0) (g ▸ (guardCode f).property) (h ▸ (headCode f).property)
  wf := by unfold Indreln.WellFormed; exact of_decide_eq_true (by lem_rfl)
  fresh := by unfold Indreln.Source.Fresh; exact of_decide_eq_true (by lem_rfl)
  deps := by unfold Indreln.Source.Dependencies; exact of_decide_eq_true (by lem_rfl)
  request i j := by cases Fin.eq_zero i; exact j.elim0

private theorem specializes (f : Start) : Specializes group () (presentation f) where
  requests := rfl
  generated := by lem_rfl
  layout := by unfold context finite; congr 1; funext k; cases Fin.eq_zero k; rfl
  target k := by cases Fin.eq_zero k; lem_rfl
  fresh x := by
    cases x with
    | ctor k _ => cases Fin.eq_zero k; exact (gen.constructors (0 : Fin 1)).1
    | checker i _ => cases Fin.eq_zero i; exact (gen.fresh (0 : Fin 1)).1
    | fn i j => cases Fin.eq_zero i; exact j.elim0
  profile := .inr ⟨(by intro i; cases Fin.eq_zero i; rfl), (by intro k j; cases Fin.eq_zero k; exact j.elim0),
    (fun _ _ => rfl)⟩

/-- Specialize the earlier method at this one carrier. Agreement
below is required on every candidate for this assignment. -/
private def freeze (δ : TyEnv 1) (d : Dict δ) : Start := by
  classical
  exact fun T => if e : δ 0 = T then cast (congrArg HOL.Pointed.carrier e) d.1 else T.point

private theorem freeze_at (δ : TyEnv 1) (d : Dict δ) : freeze δ d (δ 0) = d.1 := by simp [freeze]; rfl

private theorem saved (i : Fin 2) :
    group.value value () (locate decl.span .all ms rs i) = value i () :=
  read_at (locate decl.span .all ms rs) (fun x => (group.site x ()).Value (D := D)) _ i

private theorem presents (δ : TyEnv 1) (d : Dict δ) :
    Presents value (point δ d) (specializes (freeze δ d)) (atStart (freeze δ d)).runtime := by
  intro k; cases Fin.eq_zero k
  apply heq_of_eq
  funext Y ρ
  apply Prod.ext
  · unfold original Enabled
    have e := saved 0
    change group.value value () ⟨(0 : Fin 1), none⟩ = value (0 : Fin 2) () at e
    erw [e]
    lem_rfl
  · refine Sigma.ext (by lem_rfl) (heq_of_eq ?_)
    funext j; cases Fin.eq_zero j
    dsimp only [original, result]
    have e := saved 1
    change group.value value () ⟨(0 : Fin 1), some (0 : Fin 1)⟩ = value (1 : Fin 2) () at e
    erw [e]
    lem_show d.1 = freeze δ d (δ 0)
    exact (freeze_at δ d).symm

private abbrev node (f : Start) (δ : TyEnv 1) : Indreln.Generation.Witness D δ (presentation f).block (0 : Fin 1) :=
  Indreln.Generation.Witness.node (B := (presentation f).block) (0 : Fin 1) (fun i => i.elim0) (fun i => i.elim0)

private theorem onlyNode (f : Start) (δ : TyEnv 1) {i} (v : Indreln.Generation.Witness D δ (presentation f).block i) :
    HEq (node f δ) v := by
  cases v with
  | node k xs sub =>
    cases Fin.eq_zero k
    refine heq_of_eq (a := node f δ) ?_
    unfold node
    congr 1 <;> funext j <;> exact j.elim0

/-- The single nullary node is equivalent to Unit. Neither the
predicate nor its dictionary is stored in this carrier. -/
private def carriers (f : Start) : Carriers (presentation f) D where
  results := Layouts.results []
  wit δ i _ := by
    cases Fin.eq_zero i
    exact ⟨fun _ => (), fun _ => node f δ, fun x => eq_of_heq (onlyNode f δ x), fun _ => rfl⟩

private def prog (f : Start) : Program (presentation f) :=
  .checkers _ ⟨Indreln.Compile.quantifierModel, rfl⟩ (carriers f) (fun i => by cases Fin.eq_zero i; rfl)

/-! ## One public model over all assignments -/

private abbrev qp := req.spec (Indreln.predicateTypes sig) 0
private abbrev checkScheme : Scheme := ⟨1, .arr (c.dict A) verify⟩

private def predicate (δ : TyEnv 1) (d : Dict δ) : @Val _ D δ qp.plain.body :=
  let f := freeze δ d
  Indreln.characteristic ((presentation f).block.denotes (atStart f).runtime δ) (0 : Fin 1)

private def checker (δ : TyEnv 1) (d : Dict δ) : @Val _ D δ verify :=
  let f := freeze δ d
  (prog f).runtime _ (.extra (specializes f).generated (.checker (0 : Fin 1) rfl)) δ

private def family (ty : Scheme) : Settings.Value D ty :=
  if eq : ty = checkScheme then eq.symm ▸ (checker : Settings.Value D checkScheme)
  else fun δ => (@Ty.denote _ D δ ty.body).point

private def predicates (q : Classes.Qualified) : Settings.Value D q.lower :=
  if eq : q = qp then eq.symm ▸ (predicate : Settings.Value D qp.lower)
  else fun δ => (@Ty.denote _ D δ _).point

private def after : Valuation D gen.publish where
  plain ty _ := plain ty
  qualified
    | _, .method a i _, δ => letI := D; fun (dict : Val δ (a.dict A)) =>
      (a.field_param i ▸ Classes.Dictionary.get δ dict i : Val δ (a.methods.get i).2)
    | _, .value _ q _, δ => predicates q δ
    | _, .family _ q _ ν _, δ => family ⟨_, q.lower.scheme.body.erase ν⟩ δ
    | ty, _, δ => (@Ty.denote _ D δ ty.body).point

private theorem familyAt {k} {q : Numeric.Class.Qualified} {ν ok seen ty}
    (eq : (⟨_, q.lower.scheme.body.erase ν⟩ : Scheme) = ty) :
    after.qualified ty (eq ▸ Qualified.Slot.family (g := gen.publish) k q seen ν ok) = family ty := by cases eq; rfl

private theorem checker_eq (δ : TyEnv 1) (d : Dict δ) :
    gen.observe (0 : Fin 1) after (point δ d) = checker δ d := by
  unfold Checkers.observe Operation.observe Qualified.rigidSlot
  erw [familyAt]
  change family checkScheme δ d = _
  simp [family]

private theorem publicKey (δ : TyEnv group.params.length) : group.header.Public s (Indreln.Source.memberNames ms) after.plain
    after.qualified δ () (fun _ => predicate δ) := by
  intro i; cases Fin.eq_zero i
  refine ⟨by lem_rfl, ?_⟩
  change predicates qp δ = _
  simp [predicates]; rfl

private theorem agrees (δ : TyEnv 1) (d : Dict δ) :
    let f := freeze δ d
    gen.Agrees before after (point δ d) (specializes f) (carriers f)
      (fun x => (prog f).runtime _ (.extra (specializes f).generated x) δ) := by
  intro f
  refine ⟨?_, results, ?_, ?_⟩
  · apply heq_of_eq
    unfold shape Indreln.Generation.shape
    congr 1; funext k; cases Fin.eq_zero k
    congr 1; funext i; exact i.elim0
  · intro i; cases Fin.eq_zero i
    exact ⟨(0 : Fin 1), rfl, rfl, rfl, HEq.rfl, heq_of_eq (checker_eq δ d)⟩
  · intro k; cases Fin.eq_zero k
    refine ⟨(0 : Fin 1), rfl, rfl, rfl, ?_, ?_⟩
    · exact gen.ctor_at () (0 : Fin 1)
    · exact heq_of_eq (Subsingleton.elim (α := Unit) _ _)

private theorem realized : gen.Realized trees basis.inputs before after value := by
  rintro ⟨⟩ δ
  refine ⟨_, publicKey δ, fun ds => ?_⟩
  obtain ⟨d, rfl⟩ : ∃ d, ds = (point δ d).dictionaries :=
    ⟨ds (0 : Fin 1), funext fun i => by cases Fin.eq_zero i; rfl⟩
  let f := freeze δ d
  refine ⟨atStart f, rfl, bs, presentation f, specializes f, prog f, presents δ d,
    fun _ => .leaf rfl, ?_, agrees δ d⟩
  have peers : group.predicates () δ (group.header.apply () δ (fun _ => predicate δ) (point δ d).dictionaries) =
      Indreln.characteristic ((presentation f).block.denotes (atStart f).runtime δ) := by
    funext i; cases Fin.eq_zero i; rfl
  erw [peers, Indreln.relations_characteristic]
  exact eq_of_heq (Context.back_heq (specializes f).layout _ _)

private theorem installation (isa) : (installed isa).Means basis before after := by
  refine ⟨⟨fun _ _ _ _ => rfl, ?_⟩, (installed isa).header.sound (trees := some trees) realized⟩
  intro t a b e
  cases e <;> first | rfl | contradiction

theorem modeled (isa : Bool) : (supplier isa).Models basis initial after [] :=
  ⟨before, [], methodsLaw isa, ⟨after, [], installation isa, ⟨rfl, rfl⟩, rfl⟩, rfl⟩

private theorem verified (δ : TyEnv 1) (d : Dict δ) :
    gen.observe (0 : Fin 1) after (point δ d) (gen.make (0 : Fin 1) after) = some d.1 := by
  rw [checker_eq]
  let f := freeze δ d
  let b := presentation f
  have ok := (prog f).generated_value (specializes f).generated
  have e := checker_node b (carriers f) (atStart f).runtime δ (0 : Fin 1) rfl
    (ok (.ctor (0 : Fin 1) rfl) δ) (ok (.checker (0 : Fin 1) rfl) δ)
    (fun i => i.elim0) (fun i => i.elim0) d.1
  have yes := e.mpr ⟨rfl, (fun j => j.elim0), (by lem_show f (δ 0) = d.1; exact freeze_at δ d)⟩
  exact yes

/-! ## An aliased read of both published symbols -/

private abbrev inputs := group.header.dicts ()
private abbrev demand (ty : Ty 1) : Demand := ⟨["a"], ["#dictionary:5:Probe1:C:0"], inputs.ctx, ty, [], false⟩
private def ref : Qualified.RigidRef gen.publish ["a"] [] (demand verify).locals (demand verify).ctx verify where
  key := ["Probe", "verify"]
  marked := gen.marked (0 : Fin 1)
  profile := profile
  seen := gen.seen (0 : Fin 1)
  width := ⟨Fin.elim0, fun _ h => nomatch h⟩
  dicts := inputs
  site := gen.site () (0 : Fin 1)
  args i := ⟨i, rfl⟩
  bound i := by cases Fin.eq_zero i; lem_rfl

private abbrev path (name : String) : Surface.Path := ⟨⟨default, "Alias"⟩, [⟨default, name⟩]⟩
private abbrev imported : Namespace := .table [] [] [("Alias", outline.finalScope.exports)] {}

private def useChecker : (demand verify).Term gen.publish imported (.ident (path "verify")) :=
  ⟨.form (.inr (.inr (.rigid (ls := (demand verify).locals) (p := path "verify") ref (by lem_rfl)
    (.child (m := outline.finalScope.exports) rfl (by lem_rfl) (.value (by lem_rfl)))))) (fun i => i.elim0),
    by intro i; exact i.elim0⟩

private def ctorRef : Ref gen.publish.frag 1 := ⟨_, ⟨_, gen.ctorSeen (0 : Fin 1)⟩, Fin.elim0⟩

private theorem ctorType : ctorRef.type = tree := gen.ctor_at () (0 : Fin 1)

private def useCtor : (demand tree).Term gen.publish imported (.ident (path "Step_witness")) := by
  rw [← ctorType]
  refine ⟨Expression.Tree.global (F := gen.publish.frag) (ps := ["a"]) (p := path "Step_witness")
    (ls := (demand tree).locals) (k := ["Probe", "Step_witness"]) ctorRef (by lem_rfl)
    (.child (m := outline.finalScope.exports) rfl (by lem_rfl) (.value (by lem_rfl))) (by lem_rfl), ?_⟩
  trivial

private abbrev client : Surface.ExprNode :=
  .app ⟨default, .ident (path "verify")⟩ ⟨default, .ident (path "Step_witness")⟩

private def use : (demand (maybeTy A)).Term gen.publish imported client :=
  ⟨.app useChecker.val useCtor.val, useChecker.property, useCtor.property⟩

theorem equation (δ : TyEnv 1) (d : Dict δ) :
    Demand.denote use.val basis.inputs after δ (point δ d).dictionaries = some d.1 := by
  change gen.observe (0 : Fin 1) after (point δ d)
    (Demand.denote useCtor.val basis.inputs after δ (point δ d).dictionaries) = _
  exact verified δ d

private abbrev booleans : TyEnv 1 := fun _ => ⟨Bool, false⟩
private abbrev flag (b : Bool) := point booleans (b, true)

theorem distinguishes :
    Demand.denote use.val basis.inputs after booleans (flag true).dictionaries = some true ∧
    Demand.denote use.val basis.inputs after booleans (flag false).dictionaries = some false :=
  ⟨equation booleans (true, true), equation booleans (false, true)⟩

theorem wrong_dictionary :
    ¬ gen.Reads (0 : Fin 1) ref booleans (flag true).dictionaries (flag false) := by
  intro h
  have bad := congrArg (fun ds => (ds (0 : Fin 1)).1) (eq_of_heq h.dictionaries)
  contradiction

theorem missing_dictionary :
    ¬ ∃ r : Qualified.RigidRef gen.publish ["a"] [] [] Fin.elim0 verify, r.key = ["Probe", "verify"] := by
  rintro ⟨⟨k, _, q, seen, ν, ds, site, args, _⟩, key⟩
  change k = _ at key; subst k
  have eq : q = profile := Option.some.inj (seen.symm.trans (gen.seen (0 : Fin 1)))
  subst q
  have count : 1 = ds.length := congrArg (fun x : Qualified.RigidSite => x.dicts.length) site
  exact (args ((0 : Fin 1).cast count)).val.elim0

/-- Any model of the suffix, even with other declarations between the
publication and its use, preserves this checker's rigid assignment. -/
theorem later {isa reg' fs out u C ls ps ws names Γ ty} (xs : ChainTree (selection (target isa)) reg' gen.publish fs out u)
    (ok : xs.Models basis after C ls) (r : Qualified.RigidRef u ps ws names Γ ty) (key : r.key = ["Probe", "verify"])
    (δ : TyEnv ps.length) (ρ : @Env _ _ D δ Γ) :
    ∃! a, gen.Reads (0 : Fin 1) r δ ρ a ∧ HEq (r.value C.qualified δ ρ) (gen.observe (0 : Fin 1) after a) ∧
      gen.At trees basis.inputs before after value a := by
  have law := ((Installed.rigidCheckers_iff group gen _ trees basis before after).mp (installation isa)).2
  exact law.read (0 : Fin 1) C ((gen.saved (0 : Fin 1) after).chain ok) r key δ ρ

run_cmd do
  for n in [``whole, ``modeled, ``equation, ``distinguishes, ``wrong_dictionary, ``missing_dictionary, ``later,
      ``Checkers.Means.complete, ``Checkers.ctor_read, ``Checkers.ctor_at, ``Checkers.no_parameter, ``Checkers.same_fields] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext, ``Quot.sound, ``Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {n}"

end
end Silmaril.Logic.Lem.Reconstruction.Language.Groups.Relations.Rigid.CheckerTests
