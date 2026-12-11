module

import Silmaril.Logic.Lem.Reconstruction.Language.Groups.Rigid.Thms
import Silmaril.Logic.Lem.Reconstruction.Language.Files
import Silmaril.Logic.Lem.Reconstruction.Language.Empty
import Silmaril.Logic.Lem.Reconstruction.Language.Qualified.Meaning
import all Silmaril.Logic.Lem.Reconstruction.Language.Groups.Emit
import all Silmaril.Logic.Lem.Indreln.Source.Adapter.Polymorphic.Thms
import all Silmaril.Logic.Lem.Shallow.Notation
meta import Lean.Util.CollectAxioms

/-! # A list mode with a dictionary-dependent premise -/

namespace Silmaril.Logic.Lem.Reconstruction.Language.Groups.Relations.Rigid.Tests
open Core Elaboration Indreln.Source.Adapter
open scoped Shallow
noncomputable section

private def input := lem_files% ["probe.lem" =>
"class (C 'a) val pick : 'a -> bool end
indreln [R : forall 'a. C 'a => 'a -> 'a -> bool; solve : input -> output -> list]
Step : forall x. pick x ==> R x x
"]

private abbrev file := input.val[0]'(by decide)
private abbrev tc := file.decls[0]'(by decide)
private abbrev decl := file.decls[1]'(by decide)
private abbrev methods := match tc.val with | .classDef _ _ _ fs => fs | _ => []
private abbrev ms := match decl.val with | .relations _ ms _ => ms | _ => []
private abbrev rs := match decl.val with | .relations _ _ rs => rs | _ => []
private abbrev A : Ty 1 := .param 0
private abbrev c : Classes.Class := ⟨["Probe", "C"], [("pick", .arr A .bool)], false⟩
private abbrev selection (t : Surface.Target) : Selection := ⟨t, some {}⟩
private abbrev home := (selection .hol).scope [] file "Probe"
private abbrev cp := Classes.Adapter.classNames home "C" methods
private abbrev s := home.install cp tc.val
private abbrev g := Qualified.add {} (.cls c [0])

example : Qualified.Rule .hol {} home tc cp g (Plan.empty _ rfl) :=
  .cls c [] (.mk _ _ _ _ _ (.cons (.arr (.var 0) (.bool rfl)) .nil) (by decide)) rfl
    (fun _ _ => ⟨rfl, rfl, rfl, rfl⟩)

private abbrev req : Requirements ["a"] 1 where
  needs _ := [⟨c, 0⟩]
  order := ⟨0, fun _ => Equiv.refl _, fun _ _ => rfl⟩
  nonempty := by decide

private abbrev sig : Indreln.Signature 1 1 := fun _ => ⟨2, fun _ => A⟩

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
    exact ⟨fun _ => A, by decide, fun i _ h => by cases Fin.eq_zero i; contradiction, (0 : Fin 1), rfl, rfl⟩
  covers _ i := by cases Fin.eq_zero i; exact ⟨(0 : Fin 1), rfl⟩

private abbrev ls := ["#dictionary:5:Probe1:C:0", "x", "R"]
private abbrev Γ : Ctx 1 ls.length := (group.site ⟨(0 : Fin 1), none⟩ ()).ctx
private def pick : Qualified.Head g 1 := .method c 0 (by lem_rfl) Ty.param
private def arg : Qualified.Argument g ls Γ [] (.type ⟨c, .param 0⟩) :=
  .ordinary (fun _ h => nomatch h) rfl ⟨.need ⟨c, 0⟩, .need _, by
    intro p hp; have h : p = ⟨c, 0⟩ := List.mem_singleton.mp hp; cases h; decide +kernel⟩

private abbrev plan : Plan decl := group.plan (sp := decl.span) (ts := .all)
private def trees : plan.Terms g s := by
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0)))
  all_goals intro _
  · refine ⟨.app (.form (.inr (.inr (Qualified.Form.call (ls := ls) (ps := ["a"]) pick rfl
      (by lem_rfl) (.value (by lem_rfl)) (Fin.cons arg (fun i => i.elim0))))) (fun i => i.elim0))
      (.var (ls := ls) (i := (1 : Fin 3)) rfl rfl), ?_⟩
    exact ⟨fun i => i.elim0, trivial⟩
  · exact ⟨.var (ls := ls) (i := (1 : Fin 3)) rfl rfl, trivial⟩
  · exact ⟨.var (ls := ls) (i := (1 : Fin 3)) rfl rfl, trivial⟩

private abbrev D := Layouts.types []
private def before : Valuation D g where
  plain ty _ δ := (@Ty.denote _ D δ ty.body).point
  qualified
    | _, .method a i _, δ => letI := D; fun (dict : Val δ (a.dict A)) =>
      (a.field_param i ▸ Classes.Dictionary.get δ dict i : Val δ (a.methods.get i).2)
    | ty, _, δ => (@Ty.denote _ D δ ty.body).point

example : Qualified.Selectors c before.qualified :=
  fun i => by cases Fin.eq_zero i; exact ⟨by lem_rfl, fun _ _ => rfl⟩

private def value := Plan.denote (fun i ν => (trees i ν).val) (.unused D) before

private abbrev point (flag : Bool) : Assignment group D :=
  ⟨(), fun _ => ⟨Bool, false⟩, Fin.cons (fun _ => flag, true) (fun i => i.elim0)⟩

/-- Present the same premise in a world whose lexical pick has already
been applied to the chosen dictionary. Agreement is proved below. -/
private def bs := ms.map fun m => {m with scheme := Classes.Source.withoutClasses m.scheme}

private abbrev selector : Scheme := ⟨1, .arr A .bool⟩
private abbrev Pick := (a : HOL.Pointed) → a.carrier → Bool
private def select (T : TypeModel) (test : Pick) : @Model T (single selector)
  | _, .fresh, δ => test (δ 0)

private def atPick (test : Pick) : World :=
  (World.start (policy .hol) D).batch (F := single selector)
    (fun k => if k == ["Probe", "pick"] then some ⟨selector, .fresh⟩ else none)
    (select D test) (fun [T : TypeModel] => select T test) [] (Single.symbolEq selector)

private abbrev constant (flag : Bool) : Pick := fun _ _ => flag
private abbrev world (flag : Bool) := atPick (constant flag)

private abbrev ctx (test : Pick) := Indreln.Source.context (environment s) (atPick test) s bs ["a"] sig
private abbrev row := rs.get (0 : Fin 1)
private abbrev localTy : Ctx 1 1 := fun _ => A

private def guardCode (test : Pick) :=
  ((Indreln.Source.preparePremise (ctx test) ["x"] none 16 row.premise).bind
    (·.finish localTy)).toOption.get (by lem_rfl)

private def headCode (test : Pick) :=
  ((Indreln.Source.prepareAtom (ctx test) ["x"] none 16 row.relation.span row.relation.val row.args).bind
    (·.finish localTy)).toOption.get (by lem_rfl)

private def presentation (test : Pick) : Linked (atPick test) s bs rs where
  ps := ["a"]
  rigid := by decide
  sig := sig
  headers i := by
    cases Fin.eq_zero i
    exact ⟨rfl, .arr (.var 0) (.arr (.var 0) (.bool rfl))⟩
  clauses _ := ⟨"Step", ⟨1, localTy⟩, (guardCode test).val, (headCode test).val⟩
  links k := by
    cases Fin.eq_zero k
    exact .mk (c := ctx test) (r := row) localTy
      (by unfold Indreln.Source.LocalScope; exact of_decide_eq_true (by lem_rfl))
      (fun i _ h => by cases Fin.eq_zero i; contradiction) (guardCode test).property (headCode test).property
  wf := by unfold Indreln.WellFormed; exact of_decide_eq_true (by lem_rfl)
  fresh := by unfold Indreln.Source.Fresh; exact of_decide_eq_true (by lem_rfl)
  deps := by unfold Indreln.Source.Dependencies; exact of_decide_eq_true (by lem_rfl)
  request i j := by
    cases Fin.eq_zero i
    cases Fin.eq_zero j
    exact (Indreln.Source.readMode none 2 ((bs.get (0 : Fin 1)).functions.get (0 : Fin 1)).2).toOption.get (by lem_rfl)

private theorem specializes (test : Pick) : Specializes group () (presentation test) where
  requests := rfl
  generated := by lem_rfl
  layout := by
    unfold context finite
    congr 1; funext k; cases Fin.eq_zero k; rfl
  target k := by cases Fin.eq_zero k; lem_rfl
  fresh x := by
    cases x with
    | ctor k h =>
      have no : ∀ i, ¬ HasW bs i := by intro i; cases Fin.eq_zero i; decide
      exact (no _ h).elim
    | checker i h => cases Fin.eq_zero i; contradiction
    | fn i j => cases Fin.eq_zero i; cases Fin.eq_zero j; exact ⟨rfl, rfl, by lem_rfl, rfl⟩
  profile := .inl ⟨rfl, fun i j => by cases Fin.eq_zero i; cases Fin.eq_zero j; exact ⟨by lem_rfl, by lem_rfl⟩⟩

private def program (test) :=
  (Polymorphic.compile (presentation test) ⟨Indreln.Compile.quantifierModel, rfl⟩ (Layouts.realize []) decl.span).toOption.get
    (by lem_rfl)

private abbrev block (flag) := presentation (constant flag)
private abbrev specialized (flag) := specializes (constant flag)
private abbrev prog (flag) := program (constant flag)

private theorem saved (i : Fin 3) :
    group.value value () (locate decl.span .all ms rs i) = value i () :=
  read_at (locate decl.span .all ms rs) (fun x => (group.site x ()).Value (D := D)) _ i

private theorem project0 {Γ Δ : Ctx 1 2}
    (e : (⟨2, Γ⟩ : Pattern.Linker.Telescope 1) = ⟨2, Δ⟩)
    {δ : TyEnv 1} (ρ : @Env _ _ D δ Γ) :
    HEq ((cast (congrArg (fun q : Pattern.Linker.Telescope 1 => @Env _ _ D δ q.2) e) ρ) (0 : Fin 2))
      (ρ 0) := by
  cases eq_of_heq (Sigma.mk.inj e).2
  rfl

private theorem local_eq (pt : Assignment group D) (Y : Indreln.Relations D sig pt.types)
    (ρ : @Env _ _ D pt.types (group.rule () (0 : Fin 1)).locals) :
    group.env () pt.types pt.dictionaries Y (0 : Fin 1) ρ (1 : Fin 3) = ρ (0 : Fin 1) := by
  let l := Pattern.Linker.locals ["x", "R"] (Indreln.Binders.under (Indreln.predicateTypes sig) localTy)
  have eq := project0 l.property.types.symm (Indreln.Binders.extend (Indreln.characteristic Y) ρ)
  exact eq_of_heq eq

private theorem guardAt (pt : Assignment group D) (Y : Indreln.Relations D sig pt.types)
    (ρ : @Env _ _ D pt.types (group.rule () (0 : Fin 1)).locals) :
    group.Enabled value () pt.types pt.dictionaries Y (0 : Fin 1) ρ ↔ (pt.dictionaries (0 : Fin 1)).1 (ρ (0 : Fin 1)) = true := by
  unfold Enabled
  have e := saved 0
  change group.value value () ⟨(0 : Fin 1), none⟩ = value (0 : Fin 3) () at e
  erw [e]
  rw [← local_eq pt Y ρ]; apply Iff.of_eq; lem_rfl

private theorem head (pt : Assignment group D) (Y : Indreln.Relations D sig pt.types)
    (ρ : @Env _ _ D pt.types (group.rule () (0 : Fin 1)).locals) :
    group.result value () pt.types pt.dictionaries Y (0 : Fin 1) ρ =
      (⟨(0 : Fin 1), fun _ => ρ (0 : Fin 1)⟩ : Indreln.Fact D sig pt.types) := by
  unfold result
  congr 1
  funext j
  refine Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0)) j
  · have e := saved 1
    change group.value value () ⟨(0 : Fin 1), some (0 : Fin 2)⟩ = value (1 : Fin 3) () at e
    erw [e]
    exact local_eq pt Y ρ
  · have e := saved 2
    change group.value value () ⟨(0 : Fin 1), some (1 : Fin 2)⟩ = value (2 : Fin 3) () at e
    erw [e]
    exact local_eq pt Y ρ

private theorem agreeAt (pt : Assignment group D) (test : Pick)
    (eq : test (pt.types (0 : Fin 1)) = (pt.dictionaries (0 : Fin 1)).1) :
    Presents value pt (specializes test) (atPick test).runtime := by
  intro k
  cases Fin.eq_zero k
  apply heq_of_eq
  funext Y ρ
  apply Prod.ext
  · refine (propext (guardAt pt Y ρ)).trans ?_; rw [← eq]; lem_rfl
  · refine (head pt Y ρ).trans ?_
    refine Sigma.ext (by lem_rfl) (heq_of_eq ?_)
    funext j
    refine Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0)) j <;> lem_rfl

private theorem guard (flag : Bool) (Y : Indreln.Relations D sig (point flag).types)
    (ρ : @Env _ _ D (point flag).types (group.rule () (0 : Fin 1)).locals) :
    group.Enabled value () (point flag).types (point flag).dictionaries Y (0 : Fin 1) ρ ↔ flag = true :=
  guardAt (point flag) Y ρ

private theorem agree (flag : Bool) : Presents value (point flag) (specialized flag) (world flag).runtime :=
  agreeAt (point flag) (constant flag) rfl

private def checked (t : Surface.Target) (flag : Bool) (on : selected t .all = true) :
    Rigid.Binding t trees (.unused D) before (point flag) (block flag) :=
  ⟨on, specialized flag, agree flag, fun _ => .leaf (by lem_rfl), prog flag, of_decide_eq_true (by lem_rfl), by lem_rfl⟩

open Indreln.Generation
private abbrev k (flag : Bool) : Slot (block flag).block := (0 : Fin 1)
private abbrev rel (flag) := (clause (block flag).block (k flag)).head.rel
private abbrev fn (flag) : Indreln.Source.Functions bs (rel flag) := ⟨0, of_decide_eq_true (by lem_rfl)⟩
private def solve (flag) : Indreln.Source.Adapter.Item (block flag) := .fn (rel flag) (fn flag)
private abbrev ns : Namespace :=
  .table [] [] [("Alias", (s.install (publication s ms rs) decl.val).exports)] {}
private abbrev path : Surface.Path := ⟨⟨default, "Alias"⟩, [⟨default, "solve"⟩]⟩

private abbrev demand : Demand := ⟨["a"], [], Fin.elim0, .arr A (.list A), [], false⟩

private theorem imported (flag) : Use (point flag) (solve flag) (point flag) ns demand path :=
  ⟨rfl, rfl, rfl, heq_of_eq (by lem_rfl), rfl,
    .child (m := (s.install (publication s ms rs) decl.val).exports) rfl (by lem_rfl) (.value (by lem_rfl)), trivial⟩

private abbrev ground : Demand := ⟨[], [], Fin.elim0, .arr .bool (.list .bool), [], false⟩

theorem ground_rejected : ¬ Use (point true) (solve true) (point true) ns ground path :=
  fun wrong => (show ([] : List String) ≠ ["a"] by decide) wrong.params

theorem other_dictionary : ¬ Use (point true) (solve true) (point false) ns demand path := by
  intro wrong
  have d := Assignment.mk.inj wrong.same
  have yes := congrArg (fun ds => (ds (0 : Fin 1)).1 false) (eq_of_heq d.2.2)
  contradiction

/-- Even a fresh attempt to justify the old program fails on the open premise. -/
theorem incompatible : ¬ Presents value (point false) (specialized true) (world true).runtime := by
  intro wrong
  have same := eq_of_heq ((wrong (0 : Fin 1)).trans ((agree true (0 : Fin 1)).symm))
  have e := congrArg Prod.fst (congrFun (congrFun same ⊥) (fun _ => true))
  exact Bool.false_ne_true ((guard false _ _).mp (e.mpr ((guard true _ _).mpr rfl)))

private def answer (flag : Bool) : Bool → List Bool :=
  cast (by lem_rfl) ((prog flag).runtime _ (.extra (specialized flag).generated (solve flag)) (point flag).types)

private abbrev mode (flag) := (block flag).mode (rel flag) (fn flag)
private abbrev args (flag x : Bool) : @Env _ _ D (point flag).types (Positions.types (mode flag) true) := fun _ => x

theorem picked (x : Bool) : answer true x = [x] := by
  have ok : Applicable (world true).runtime (clause (block true).block (k true))
      ((mode true).inputs (Positions.expand (mode true) true (args true x))) (fun _ => x) := by
    refine ⟨⟨by lem_rfl, by lem_show (true = true); rfl⟩, funext ?_⟩
    refine Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0)) <;> lem_rfl
  have h := list_leaf (block true) ((prog true).carriers (specialized true).generated) (world true).runtime
    (point true).types (k true) (fn true) (by lem_rfl) (by lem_rfl) (by lem_rfl)
    (of_decide_eq_true (by lem_rfl)) ((prog true).ready (rel true) (fn true)).1
    ((checked .hol true rfl).means.2.2 (solve true)) (args true x) (fun _ => x) ok
  exact Eq.mp (by lem_rfl) h

private theorem empty :
    (block false).block.denotes (world false).runtime (point false).types ≤ ⊥ := by
  apply (block false).induction
  intro j ρ bad
  cases Fin.eq_zero j
  have eq := congrArg Prod.fst (congrFun (congrFun (eq_of_heq (agree false (0 : Fin 1))) ⊥) ρ)
  exact (Bool.false_ne_true ((guard false _ _).mp (eq.mpr bad))).elim

theorem skipped (x : Bool) : answer false x = [] := by
  obtain ⟨hw, rows⟩ := (checked .hol false rfl).means.2.2 (solve false)
  obtain ⟨xs, y, facts, _, select, eq⟩ := rows (args false x)
  have nil : xs = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro a ha
    obtain ⟨z, v, _, ok, _⟩ := (facts a).mp ha
    exact empty _ ((valid_iff (world false).runtime (block false).all_conjunctive z).mp ⟨v, ok⟩)
  subst xs
  let zero : Mode.Result ((mode false).Payload D (point false).types (block false).block) (mode false).choice :=
    (show Choice.list = (mode false).choice by lem_rfl) ▸ []
  have hy : y = zero := Except.ok.inj (select.symm.trans (by lem_rfl))
  subst y
  exact Eq.mp (by lem_rfl) eq

/-- A single dictionary-free operation cannot implement both readings. -/
theorem no_common_value : ¬ ∃ f : Bool → List Bool, ∀ flag, f = answer flag := by
  rintro ⟨f, eq⟩
  have conflict := congrFun ((eq true).symm.trans (eq false)) false
  rw [picked, skipped] at conflict; cases conflict

private theorem imported_answer (t : Surface.Target) (on : selected t .all = true) (flag : Bool) {z : World}
    (ext : Extension ((world flag).install ((prog flag).package (checked t flag on).advertised)) z) :
    let f := checked t flag on
    let ty := Scheme.mk (block flag).ps.length (solve flag).type
    let sym := (Hom.right.comp ext.hom) ty (.extra f.spec.generated (solve flag))
    z.lookup ["Probe", "solve"] = some ⟨ty, sym⟩ ∧
    HEq (z.runtimeAt ext.types_eq ty sym (point flag).types) (answer flag) := by
  let f := checked t flag on
  obtain ⟨_, _, key, law⟩ := f.read ext (solve flag) (imported flag)
  have named : s.key (solve flag).name = ["Probe", "solve"] := by lem_rfl
  refine ⟨named ▸ key, ?_⟩
  have eq := (law _).mp (f.means.2.2 (solve flag))
  refine (heq_of_eq eq.symm).trans ?_
  unfold answer
  exact (cast_heq (β := Bool → List Bool) (by lem_rfl)
    ((prog flag).runtime _ (.extra (specialized flag).generated (solve flag)) (point flag).types)).symm

run_cmd do
  for n in [``checked, ``imported_answer, ``ground_rejected, ``other_dictionary, ``incompatible, ``picked, ``skipped, ``no_common_value,
      ``Specializes.mode_at, ``typed_iff, ``Presents.least, ``Presents.public_eq, ``Binding.typed, ``Binding.installed, ``Binding.read] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext, ``Quot.sound, ``Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {n}"

end
end Silmaril.Logic.Lem.Reconstruction.Language.Groups.Relations.Rigid.Tests
