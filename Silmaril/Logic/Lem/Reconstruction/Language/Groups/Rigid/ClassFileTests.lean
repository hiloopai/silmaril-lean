module

import all Silmaril.Logic.Lem.Reconstruction.Language.Groups.Rigid.Tests
import Silmaril.Logic.Lem.Reconstruction.Language.Install
meta import Lean.Util.CollectAxioms

/-! # A class and its generated list mode in one typed file -/

namespace Silmaril.Logic.Lem.Reconstruction.Language.Groups.Relations.Rigid.Tests
open Core Elaboration
open scoped Shallow
noncomputable section

private abbrev pos : Position ms := ⟨(0 : Fin 1), (0 : Fin 1)⟩
private abbrev profile : Numeric.Class.Qualified :=
  ⟨⟨⟨["a"], []⟩, [], .arr (.param 0) (.list (.param 0))⟩, [.ordinary ⟨c, 0⟩]⟩

private theorem onlyPos (p : Position ms) : p = pos := by
  obtain ⟨i, j⟩ := p; cases Fin.eq_zero i; cases Fin.eq_zero j; rfl

private abbrev noWidth : Qualified.Width profile := ⟨Fin.elim0, fun _ h => nomatch h⟩

private def modes : Modes group where
  requested := ⟨pos⟩
  only i := by cases Fin.eq_zero i; exact ⟨rfl, rfl⟩
  distinct := by decide +kernel
  fresh p := by cases onlyPos p; exact ⟨⟨rfl, rfl, by lem_rfl, rfl⟩, by lem_rfl⟩
  calls _ k := by cases Fin.eq_zero k; exact ⟨[], .guard (.app (.ident (by decide)) (.ident (by decide)))⟩
  arguments k e h := by
    cases Fin.eq_zero k
    cases h with
    | head => exact .ident (by decide)
    | tail _ h => cases h with
      | head => exact .ident (by decide)
      | tail _ h => cases h
  mode _ p := by
    cases onlyPos p
    exact (Indreln.Source.readMode none 2 ((ms.get pos.1).functions.get pos.2).2).toOption.get (by lem_rfl)
  lists _ p := by cases onlyPos p; exact ⟨by lem_rfl, by lem_rfl⟩
  unambiguous _ := List.nodup_singleton _
  body _ := profile.plain.scheme.body
  site _ p := by cases onlyPos p; lem_rfl

private abbrev target (isa : Bool) : Surface.Target := if isa then .isabelle else .hol

private def classDecl (isa) : Installed (target isa) {} home tc cp g := by
  cases isa <;> exact ⟨Plan.empty _ rfl,
    .qualified (.cls c [] (.mk _ _ _ _ _ (.cons (.arr (.var 0) (.bool rfl)) .nil) (by decide)) rfl
      (fun _ _ => ⟨rfl, rfl, rfl, rfl⟩)), fun i => i.elim0⟩

private def installed (isa) : Installed (target isa) g s decl modes.publication modes.publish :=
  ⟨plan, .rigidModes group modes (by cases isa <;> rfl), trees⟩

private abbrev outline : Outline :=
  ⟨"Probe", s.install modes.publication decl.val, [.install home tc cp, .install s decl modes.publication]⟩

private def supplier (isa) : FileTree (selection (target isa)) [] {} file outline modes.publish where
  boundary := ⟨by lem_rfl, rfl, by decide +kernel⟩
  block := .step (xs := [.install home tc cp]) (ys := [.install s decl modes.publication]) tc
    (.install rfl rfl rfl (by lem_rfl) rfl (by intro h; contradiction) rfl)
    (.install rfl rfl)
    (.step (xs := [.install s decl modes.publication]) (ys := []) decl
      (.install rfl (by cases isa <;> rfl) rfl (by lem_rfl) rfl (by intro h; contradiction) rfl)
      (.install (by cases isa <;> rfl) rfl) (.done (.done rfl rfl rfl)))
  trace := .cons (.install (classDecl isa)) (.cons (.install (installed isa)) (.nil _))

theorem whole (isa) :
    FileTyped (selection (target isa)) [] {} file outline modes.publish ∧ (supplier isa).erase = file :=
  ⟨fileTyped_iff.mpr ⟨supplier isa⟩, (supplier isa).erase_eq⟩

private abbrev basis : Basis D :=
  {external := {tokens := (Inputs.unused D).tokens}, ops := (Inputs.unused D).ops}

private abbrev start := World.start (Indreln.Source.Adapter.policy .hol) D
private def initial := (Symbols.empty start).read start.runtime

private theorem methodsLaw (isa) : (classDecl isa).Means basis initial before := by
  refine ⟨⟨(fun _ _ x _ => nomatch x), fun {a} {x} _ _ => (Qualified.noSlot x).elim⟩, ?_⟩
  have ok : Qualified.Selectors c before.qualified := fun i => by cases Fin.eq_zero i; exact ⟨by lem_rfl, fun _ _ => rfl⟩
  cases isa <;> exact ok

/-- The finite presentation sees the actual method at this carrier.
Other carriers cannot affect this instance of the finite program. -/
private def freeze (pt : Assignment group D) : Pick := by
  classical
  exact fun T x => (pt.dictionaries (0 : Fin 1)).1
    (if e : T = pt.types (0 : Fin 1) then cast (congrArg HOL.Pointed.carrier e) x else (pt.types (0 : Fin 1)).point)

private theorem freeze_at (pt : Assignment group D) :
    freeze pt (pt.types (0 : Fin 1)) = (pt.dictionaries (0 : Fin 1)).1 := by
  funext x; simp [freeze]; rfl

private abbrev qp := req.spec (Indreln.predicateTypes sig) 0
private abbrev Dict (δ : TyEnv 1) := @Val _ D δ (c.dict A)
private abbrev argPoint (δ : TyEnv 1) (d : Dict δ) : Assignment group D :=
  ⟨(), δ, Fin.cons d (fun i => i.elim0)⟩

private def predicate (δ : TyEnv 1) (d : Dict δ) : @Val _ D δ qp.plain.body :=
  let f := freeze (argPoint δ d)
  Indreln.characteristic ((presentation f).block.denotes (atPick f).runtime δ) (0 : Fin 1)

private def modeOp (δ : TyEnv 1) (d : Dict δ) : @Val _ D δ (.arr A (.list A)) :=
  let f := freeze (argPoint δ d)
  (program f).runtime _ (.extra (specializes f).generated (.fn (0 : Fin 1) (0 : Fin 1))) δ

private abbrev Op (q : Numeric.Class.Qualified) :=
  ∀ (ν : Qualified.Width q) (δ : TyEnv q.plain.params.types.length), @Val _ D δ (q.lower.scheme.body.erase ν.val)
private def modeOps (q : Numeric.Class.Qualified) : Op q :=
  if h : q = profile then h.symm ▸ (fun _ δ d => modeOp δ d : Op profile)
  else fun _ δ => (@Ty.denote _ D δ _).point

private def predOps (q : Classes.Qualified) : Settings.Value D q.lower :=
  if h : q = qp then h.symm ▸ (fun δ d => predicate δ d : Settings.Value D qp.lower)
  else fun δ => (@Ty.denote _ D δ _).point

private def after : Valuation D modes.publish where
  plain t _ δ := (@Ty.denote _ D δ t.body).point
  qualified
    | _, .method a i _, δ => letI := D; fun (dict : Val δ (a.dict A)) =>
      (a.field_param i ▸ Classes.Dictionary.get δ dict i : Val δ (a.methods.get i).2)
    | _, .value _ q _, δ => predOps q δ
    | _, .family _ q _ ν ok, δ => modeOps q ⟨ν, ok⟩ δ
    | t, _, δ => (@Ty.denote _ D δ t.body).point

private theorem mode_eq (pt : Assignment group D) :
    modes.observe pos after pt = modeOp pt.types (pt.dictionaries (0 : Fin 1)) := by
  change modeOps profile noWidth pt.types (pt.dictionaries (0 : Fin 1)) = _
  simp [modeOps]; rfl

private theorem predKey : (Qualified.inventory modes.publish).context.qualified.lookup ["Probe", "R"] = some qp :=
  by lem_rfl

private theorem publicKey (δ : TyEnv group.params.length) : group.header.Public s (Indreln.Source.memberNames ms) after.plain
    after.qualified δ () (fun _ => predicate δ) := by
  intro i; cases Fin.eq_zero i
  refine ⟨predKey, ?_⟩
  change predOps qp δ = _
  simp [predOps]; rfl

private theorem realized : modes.Realized trees basis.inputs before after value := by
  rintro ⟨⟩ δ
  refine ⟨_, publicKey δ, fun ds => ?_⟩
  obtain ⟨d, rfl⟩ : ∃ d, ds = (argPoint δ d).dictionaries :=
    ⟨ds (0 : Fin 1), funext fun i => by cases Fin.eq_zero i; rfl⟩
  let pt := argPoint δ d
  let f := freeze pt
  refine ⟨atPick f, rfl, bs, presentation f, specializes f, program f, agreeAt pt f (freeze_at pt),
    fun _ => .leaf (by lem_rfl), ?_, ?_⟩
  · have peers : group.predicates () δ (group.header.apply () δ (fun _ => predicate δ) pt.dictionaries) =
        Indreln.characteristic ((presentation f).block.denotes (atPick f).runtime δ) := by
      funext i; cases Fin.eq_zero i; rfl
    erw [peers, Indreln.relations_characteristic]
    exact eq_of_heq (Context.back_heq (specializes f).layout _ _)
  · intro p; cases onlyPos p
    exact ⟨⟨(0 : Fin 1), (0 : Fin 1)⟩, ⟨rfl, rfl, rfl, HEq.rfl, HEq.rfl⟩, heq_of_eq (mode_eq pt)⟩

private theorem retains : before.Retains after := by
  refine ⟨(fun _ _ x _ => nomatch x), ?_⟩
  intro t a b e
  cases e <;> first | rfl | contradiction

private theorem installation (isa) : (installed isa).Means basis before after :=
  ⟨retains, (installed isa).header.sound (trees := some trees) realized⟩

theorem modeled (isa : Bool) : (supplier isa).Models basis initial after [] :=
  ⟨before, [], methodsLaw isa, ⟨after, [], installation isa, ⟨rfl, rfl⟩, rfl⟩, rfl⟩

private abbrev inputs := group.header.dicts ()
private abbrev demandAt : Demand := ⟨["a"], ["#dictionary:5:Probe1:C:0"], inputs.ctx, .arr A (.list A), [], false⟩
private def ref : Qualified.RigidRef modes.publish ["a"] [] demandAt.locals demandAt.ctx demandAt.type where
  key := ["Probe", "solve"]
  marked := modes.marked pos
  profile := profile
  seen := modes.seen pos
  width := noWidth
  dicts := inputs
  site := modes.site () pos
  args i := ⟨i, rfl⟩
  bound i := by cases Fin.eq_zero i; lem_rfl

private abbrev importedNS : Namespace := .table [] [] [("Alias", outline.finalScope.exports)] {}

private theorem resolves : importedNS.Resolves (components path) ref.key :=
  .child (m := outline.finalScope.exports) rfl (by lem_rfl) (.value (by lem_rfl))

private def useMode : demandAt.Term modes.publish importedNS (.ident path) :=
  ⟨.form (.inr (.inr (.rigid (ls := demandAt.locals) (p := path) ref (by lem_rfl) resolves)))
    (fun i => i.elim0), by intro i; exact i.elim0⟩

private theorem read_eq (flag : Bool) :
    Demand.denote useMode.val basis.inputs after (point flag).types (point flag).dictionaries = answer flag := by
  change modes.observe pos after (point flag) = _
  rw [mode_eq]
  have eq : freeze (argPoint (point flag).types ((point flag).dictionaries (0 : Fin 1))) = constant flag := by
    funext T x; rfl
  unfold modeOp
  rw [eq]; lem_rfl

theorem distinguishes (x : Bool) :
    Demand.denote useMode.val basis.inputs after (point true).types (point true).dictionaries x = [x] ∧
    Demand.denote useMode.val basis.inputs after (point false).types (point false).dictionaries x = [] := by
  rw [read_eq true, read_eq false]
  exact ⟨picked x, skipped x⟩

/-- Matching the parameter names alone cannot hide a free dictionary. -/
theorem missing_dictionary :
    ¬ ∃ r : Qualified.RigidRef modes.publish ["a"] [] [] Fin.elim0 (.arr A (.list A)),
      r.key = ["Probe", "solve"] := by
  rintro ⟨⟨k, _, q, seen, ν, ds, site, args, _⟩, key⟩
  change k = _ at key
  subst k
  have eq : q = profile := Option.some.inj (seen.symm.trans (modes.seen pos))
  subst q
  have count : 1 = ds.length := congrArg (fun x : Qualified.RigidSite => x.dicts.length) site
  exact (args ((0 : Fin 1).cast count)).val.elim0

theorem wrong_dictionary :
    ¬ modes.Reads pos ref (point true).types (point true).dictionaries (point false) := by
  intro h
  have bad := congrArg (fun ds => (ds (0 : Fin 1)).1 false) (eq_of_heq h.dictionaries)
  contradiction

run_cmd do
  for n in [``whole, ``modeled, ``distinguishes, ``missing_dictionary, ``wrong_dictionary, ``Modes.no_specialization, ``Qualified.realizes] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext, ``Quot.sound, ``Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {n}"

end
end Silmaril.Logic.Lem.Reconstruction.Language.Groups.Relations.Rigid.Tests
