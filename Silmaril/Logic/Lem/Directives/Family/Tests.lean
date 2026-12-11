module

import Silmaril.Logic.Lem.Directives.Family.Thms
import Silmaril.Logic.Lem.Development.Targets.Equations.Instances
import all Silmaril.Logic.Lem.Shallow.Notation
meta import Silmaril.Logic.Lem.Directives.Family.Sites

/-! # An inexhaustive imported family and one coherent model for every case law and claim -/

namespace Silmaril.Logic.Lem.Directives.Family.Tests
open Core
open scoped Shallow

private def files := lem_files% [
  "client.lem" => "import Flags
declare pattern_match inexhaustive bool = [ Flags.active ] Flags.split
let active = false
assert use : Flags.split active false true",
  "flags.lem" => "let active = true
val split : forall 'a. bool -> 'a -> 'a -> 'a
let split b hit miss = if b then hit else miss"]

private def d := lem_link% files with (rules .hol) TypeModel.unit (adapter .hol .unit).hooks
private abbrev b := d.development
private abbrev a := (CrossTarget.Scheduled.sites b.files)[0]'(by decide +kernel)
private def q := (checkSite .hol a).toOption.get (by lem_rfl)

set_option maxRecDepth 65536
open Development (runtime)
local instance : TypeModel := a.before.types

variable {n : Nat} (σ : Fin q.params.length → Ty n) (δ : TyEnv n)

private abbrev L := q.atTypes σ
private abbrev M := (runtime a.before).terms
private def z : Fin q.paths.length := ⟨0, by decide +kernel⟩
private theorem only (i : Fin q.paths.length) : i = z := by
  have h : q.paths.length = 1 := by lem_rfl
  apply Fin.ext
  omega

private theorem nullary : (L σ).count z = 0 := by lem_rfl
private def payload : (L σ).Payload (D := a.before.types) δ :=
  ⟨z, fun j => (j.cast (nullary σ)).elim0⟩

private theorem one (p : (L σ).Payload (D := a.before.types) δ) : p = payload σ δ := by
  obtain ⟨i, vs⟩ := p
  cases only i
  exact congrArg (fun vs => (⟨z, vs⟩ : (L σ).Payload (D := a.before.types) δ))
    (funext fun j => (j.cast (nullary σ)).elim0)

private def cp := q.casePath.get (by lem_rfl)
private theorem has : q.casePath = some cp := by lem_rfl

private theorem carrier : Bool = Val δ (q.atTypes σ).carrier := by lem_rfl
private def flag (x : Bool) := cast (carrier σ δ) x
private theorem ctor : q.make σ M δ (payload σ δ) = flag σ δ true := by lem_rfl

private theorem model (r : Ty n) : q.Realizes σ M δ r := by
  refine ⟨⟨(fun p t _ => (one σ δ p).trans (one σ δ t).symm), ?_⟩, ?_⟩
  · intro ex
    have : (L σ).exhaustive = false := by lem_rfl
    exact (Bool.false_ne_true (this.symm.trans ex)).elim
  · intro p hp
    cases Option.some.inj (hp.symm.trans has)
    constructor
    · intro y bs alt
      rw [one σ δ y, ctor]
      lem_rfl
    · intro no x miss bs alt
      have f : x = flag σ δ false := by
        obtain ⟨y, rfl⟩ := (Equiv.cast (carrier σ δ)).surjective x
        cases y
        · rfl
        · exact (miss ⟨_, ctor σ δ⟩).elim
      rw [f]
      lem_rfl

private theorem mem : a ∈ CrossTarget.Scheduled.sites b.files := List.getElem_mem _

example : Elaboration.InSources files.val a.scope.path a.decl.val ∧ Elaboration.active .hol a.decl.val :=
  scheduled b mem

private theorem observed :
    (a.scope.path, a.decl.span.start.offset, q.family.constructors, q.family.eliminator) =
      (["Client"], 13, [["Flags","active"]], some ["Flags","split"]) := by lem_rfl

private def marked := Elaboration.Namespace.table [] [] []
  {sources := [(["Flags", Classes.Adapter.qualifiedTag "split"], a.decl.val)]}
example : plain marked cp ["Flags","split"] (q.caseFn cp has).ref.scheme = false := by lem_rfl

private def accepts (ts : Surface.Targets) (ex : Bool) (ps : List Surface.Path)
    (e : Option Surface.Path) :=
  (check a.before.lookup a.scope.visible .hol a.decl.span
    (.directive (.patternMatch ts ex q.subject q.formals ps e))).isOk

example : accepts (.only [.isabelle]) false q.paths q.casePath = false := by lem_rfl
example : accepts .all false (q.paths ++ q.paths) none = false := by lem_rfl
-- Extra default on a purported exhaustive eliminator.
example : accepts .all true q.paths q.casePath = false := by lem_rfl
-- Without the eliminator this promise type-checks, but the same image omits false.
example : accepts .all true q.paths none = true := by lem_rfl
private theorem misses_false : flag σ δ false ∉ Set.range (q.make σ M δ) := by
  rintro ⟨p, e⟩
  rw [one σ δ p, ctor] at e
  exact Bool.false_ne_true ((Equiv.cast (carrier σ δ)).injective e.symm)

example : ¬ Function.Surjective (q.make σ M δ) :=
  fun h => misses_false σ δ (h _)

private def τ : Fin q.params.length → Ty 0 := fun _ => .bool
private def active := (Shallow.value? b ["Client","active"] ⟨0, .bool⟩).get (by lem_rfl)
private def subject : Pattern.Closed b.world.frag (L τ).carrier :=
  (show (Ty.bool : Ty 0) = (L τ).carrier by lem_rfl) ▸ Indreln.Binders.global active.symbol

private def args (j : Fin q.paths.length) : Pattern.Closed b.world.frag ((L τ).branch .bool j) :=
  (show (Ty.bool : Ty 0) = (L τ).branch .bool j by rw [only j]; lem_rfl) ▸ .bool false

private def fallback : Layout.Default q.exhaustive (Pattern.Closed b.world.frag (Ty.bool : Ty 0)) :=
  fun _ => .bool true
private def call := (L τ).call ((q.elim τ has .bool).map a.through.hom) subject args fallback
private def concrete := (Shallow.namedClaim b ["Client","use"] (by decide +kernel)).claim

private def claim := concrete.obligation

private theorem original : b.obligations = [claim] ∧ claim.sentence = call.close := by
  refine ⟨by lem_rfl, congrArg Term.close ?_⟩
  exact Term.erase_injective ((Linker.sameSyntaxWith b.world.symbolEq concrete.term.erase call.erase).get (by lem_rfl)).down

open Development.Target
open Silmaril.Inst (Comorphism)
universe U V
variable {B : Silmaril.Inst.Institution.{U, V, 0, 0, 1}} {c : Comorphism Core.institution B}
  (E : EquationCompiler c)

private def Joint : Prop :=
  ∃ N : B.Mod (c.sig b.world.frag), E.Solves b.files.extension N ∧
    (∀ row ∈ goals c b, (B.I.obj _).Sat N row.2) ∧
    (B.I.obj _).Sat N (E.emit call (.bool true)) ∧
    (∀ {m} (s : Fin q.params.length → Ty m) r row,
      row ∈ q.hits s has a.through.hom r E.emit → (B.I.obj _).Sat N row.2) ∧
    (let A := (c.mod _ N).reduct a.through.hom
     ∀ {m} (s : Fin q.params.length → Ty m) δ r, q.Realizes s A.terms δ r)

private theorem joint (cover : c.ModelExpansive) : Joint E := by
  obtain ⟨N, eq⟩ := cover _ (runtime b.world)
  change c.mod _ N = runtime b.world at eq
  have src : (c.mod _ N).reduct a.through.hom = runtime a.before :=
    (congrArg (Interpretation.reduct a.through.hom) eq).trans (Development.runtime_reduct _)
  have valid {m} (s : Fin q.params.length → Ty m) δ r :
      q.Realizes s ((c.mod _ N).reduct a.through.hom).terms δ r :=
    (congrArg (fun A : Interpretation a.before.frag => q.Realizes s A.terms δ r) src).mpr (model s δ r)
  have sat : (B.I.obj _).Sat N (E.emit call (.bool true)) := by
    apply (q.target_iff τ has a.through.hom subject args fallback E N _ (fun δ => valid τ δ .bool)).mpr
    rw [eq]
    intro δ ρ
    refine .inr ⟨by lem_rfl, ?_, rfl⟩
    rintro ⟨⟨i, xs⟩, eqn⟩
    cases only i
    let _ := (runtime b.world).types
    have no : subject.eval (runtime b.world).terms δ ρ ≠
        q.make τ ((runtime b.world).reduct a.through.hom).terms δ ⟨z, xs⟩ := by
      lem_show (false ≠ true)
      exact Bool.false_ne_true
    exact no eqn.symm
  refine ⟨N, ((E.runtime_iff b _).mp eq).1, ?_, sat, ?_, @valid⟩
  swap
  · intro m s r
    exact (q.hits_iff s has a.through.hom r E N).mpr fun δ => ((valid s δ r).2 cp has).1
  simp only [goals, original.1, List.map_singleton, List.forall_mem_singleton]
  apply ((c.ρ.app _).sat N _).mpr
  rw [original.2]
  exact ((Lem.ToHOL.equation_holds_iff _ _ _).mp ((E.sat N _ _).mp sat))

example : Joint hol := joint hol Lem.ToHOL.lower_modelExpansive
example (W : HOL4.FromLem.Family.Supply) : Joint (hol4 W) := joint _ (HOL4.FromLem.Family.lower_modelExpansive W)
example : Joint isabelle := joint _ ToIsabelle.modelExpansive

-- A same-typed case operation which always chooses the constructor branch.
private def ignoresDefault : Val (Fin.elim0 : TyEnv 0) ((L τ).caseType .bool) :=
  cast (show (Bool → Bool → Bool → Bool) = Val Fin.elim0 ((L τ).caseType .bool) by lem_rfl)
    (fun _ hit _ => hit)

private theorem default_independent : (L τ).OnConstructors Fin.elim0 (q.make τ M Fin.elim0) ignoresDefault ∧
    ¬ (L τ).OnMiss Fin.elim0 (q.make τ M Fin.elim0) ignoresDefault := by
  constructor
  · intro p bs alt
    rw [one τ Fin.elim0 p]
    lem_rfl
  · intro law
    let bs : (L τ).Branches (D := a.before.types) Fin.elim0 .bool :=
      fun j => Curried.curry Fin.elim0 ((L τ).fields j) .bool (fun _ => false)
    have bad := law (by lem_rfl) _ (misses_false τ Fin.elim0) bs (fun _ => true)
    have hit : (L τ).run Fin.elim0 ignoresDefault (flag τ Fin.elim0 false) bs (fun _ => true) = false := by
      lem_rfl
    exact Bool.false_ne_true (hit.symm.trans bad)

end Silmaril.Logic.Lem.Directives.Family.Tests
