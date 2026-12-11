module

import Silmaril.Logic.Lem.Directives.Family.Priority.Thms
import Silmaril.Logic.Lem.Development.Targets.Equations.Instances
import all Silmaril.Logic.Lem.Pattern.Resolver.Defs
import Silmaril.Logic.Lem.Pattern.Linker.Defs
import all Silmaril.Logic.Lem.Shallow.Notation
meta import Lean.Util.CollectAxioms

/-! # Competing families, an imported eliminator and a later local spelling -/

namespace Silmaril.Logic.Lem.Directives.Family.Priority.Tests
open Core Elaboration
open scoped Shallow
set_option maxRecDepth 65536

private def files := lem_files% [
  "flags.lem" => "let yes = true
let no = false
val both : forall 'r. bool -> 'r -> 'r -> 'r
let both b y n = if b then y else n
val single : forall 'r. bool -> 'r -> 'r -> 'r
let single b y d = if b then y else d",
  "registry.lem" => "open import Flags
declare pattern_match exhaustive bool = [ yes; no ] both
declare {hol} pattern_match inexhaustive bool = [ yes ] single
let single = false"]

private def client := lem_files% [
  "client.lem" => "open import Flags Registry
let part (b : bool) = match b with yes -> true | _ -> false end
let all (b : bool) = match b with Flags.yes -> true | Flags.no -> false end"]

private def combined (t : Surface.Target) :=
  (adapter t .unit).combine (Pattern.Linker.adapter t .unit) rfl

private def hol := lem_link% files with _ TypeModel.unit (combined .hol).hooks
private def isa := lem_link% files with _ TypeModel.unit (combined .isabelle).hooks

private abbrev Use := Namespace × Surface.Path × Surface.Expr × Pattern.Expression.Rows

/-- Read the original match and parameter annotation from each
definition job, in its pre-definition namespace. -/
private def uses {t w reg fs} (b : Build t reg w fs) : List Use :=
  let f := client.val[0]'(by decide +kernel)
  let s := fileScope b.exports b.world f "Client"
  let jobs := ((Elaboration.layout t default 32 s f.decls).toOption.map (·.val.2)).getD []
  jobs.filterMap fun job => do
    let .definition _ env _ ⟨_, .lambda [binder] ⟨_, .cases (some u) rows⟩⟩ := job | none
    let (_, some ⟨_, .app path []⟩) ← simple binder | none
    let d ← (domainIn env 32 [] binder none).toOption
    guard (d.val = ("b", .bool))
    return (env, path, u, rows)

private def observeAll {t w reg fs} (b : Build t reg w fs) : List (Option (Nat × Key)) :=
  (uses b).map fun (env, path, _, rows) => do
    let c ← (column env ["b"] path (rows.map Prod.fst)).toOption
    let .ok (some win) := linked c t b | none
    return (win.site.decl.span.start.line, ← win.checked.family.eliminator)

private theorem bothTargets :
    observeAll hol.development = [some (3, ["Flags","single"]), some (2, ["Flags","both"])] ∧
    observeAll isa.development = [some (2, ["Flags","both"]), some (2, ["Flags","both"])] := by
  constructor <;> lem_rfl

namespace IsabelleChoice
private abbrev bI := isa.development
private def input := (uses bI)[0]'(by decide +kernel)
private def col := (column input.1 ["b"] input.2.1 (input.2.2.2.map Prod.fst)).toOption.get (by lem_rfl)
private def wide := (linked col .isabelle bI).toOption.join.get (by lem_rfl)
private def subst : Fin wide.checked.params.length → Ty 0 := fun _ => .bool
private abbrev lay := wide.layout subst
private abbrev locals : Pattern.Locals 0 := [("b", .bool)]
private def op := wide.checked.casePath.get (by lem_rfl)
private theorem present : wide.checked.casePath = some op := by lem_rfl

private theorem callback (i : Fin wide.checked.paths.length) : lay.branch .bool i = .bool := by
  have len : wide.checked.paths.length = 2 := by lem_rfl
  obtain ⟨k, h⟩ := i
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;> lem_rfl

private def var : Term bI.world.frag locals.ctx .bool := .var (Γ := locals.ctx) 0
private def call : Term bI.world.frag locals.ctx .bool :=
  wide.call subst present ((show Ty.bool = lay.carrier by lem_rfl) ▸ var)
    (fun i => (callback i).symm ▸ .bool (i.val == 0))
    (fun h => (Bool.noConfusion ((show wide.checked.exhaustive = true by lem_rfl).symm.trans h)))

open Development.Target
private theorem model :
    ∃ X, isabelle.Solves bI.files.extension X ∧ (isabelle.emit call var).holds X := by
  let X := ToIsabelle.expand (Development.runtime bI.world)
  refine ⟨X, ((isabelle.runtime_iff bI X).mp (ToIsabelle.restrict_expand _)).1, ?_⟩
  apply (isabelle.sat X call var).mpr
  rw [show ToIsabelle.comorphism.mod _ X = Development.runtime bI.world from ToIsabelle.restrict_expand _]
  apply (Lem.ToHOL.equation_holds_iff _ _ _).mpr
  intro δ ρ
  lem_show ((if (show Bool from ρ 0) then true else false) = (show Bool from ρ 0))
  cases (show Bool from ρ 0) <;> rfl
end IsabelleChoice

private abbrev b := hol.development
private def part := (uses b)[0]'(by decide +kernel)
private def ns := part.1
private def boolPath := part.2.1
private def use := part.2.2
private abbrev ls : Pattern.Locals 0 := [("b", .bool)]
private def c := (column ns (ls.map Prod.fst) boolPath (use.2.map Prod.fst)).toOption.get (by lem_rfl)
private def win := (linked c .hol b).toOption.join.get (by lem_rfl)
private def q := win.checked
private def p := q.casePath.get (by lem_rfl)
private theorem has : win.checked.casePath = some p := by lem_rfl
private def τ : Fin win.checked.params.length → Ty 0 := fun _ => .bool
private abbrev L := win.layout τ
private def zero : Fin q.paths.length := ⟨0, by decide +kernel⟩
private theorem only (i : Fin q.paths.length) : i = zero := by
  have len : q.paths.length = 1 := by lem_rfl
  apply Fin.ext
  omega

private theorem width : L.count zero = 0 := by lem_rfl
private theorem carrier : L.carrier = .bool := by lem_rfl

local instance : TypeModel := b.world.types
private abbrev M := b.world.runtime
private abbrev prev := M.reduct win.site.through.hom

private def flag (δ : TyEnv 0) (x : Bool) : Val δ L.carrier := carrier.symm ▸ x
private def unit (δ : TyEnv 0) : L.Payload (D := b.world.types) δ :=
  ⟨zero, fun i => (i.cast width).elim0⟩

private theorem sole (δ : TyEnv 0) (arg : L.Payload (D := b.world.types) δ) : arg = unit δ := by
  obtain ⟨i, xs⟩ := arg
  cases only i
  exact congrArg (fun vs => (⟨zero, vs⟩ : L.Payload (D := b.world.types) δ)) (funext fun j => (j.cast width).elim0)

private theorem hit (δ : TyEnv 0) : q.make τ prev δ (unit δ) = flag δ true := by lem_rfl

private theorem off (δ : TyEnv 0) (x : Val δ L.carrier) (miss : x ∉ Set.range (q.make τ prev δ)) :
    x = flag δ false := by
  have all : Function.Surjective (flag δ) := by
    lem_show (Function.Surjective (id : Bool → Bool))
    exact Function.surjective_id
  obtain ⟨y, rfl⟩ := all x
  cases y
  · rfl
  · exact (miss ⟨_, hit δ⟩).elim

private theorem law (δ : TyEnv 0) : q.Realizes τ prev δ .bool := by
  refine ⟨⟨fun x y _ => (sole δ x).trans (sole δ y).symm, ?_⟩, ?_⟩
  · intro h
    have eq : L.exhaustive = false := by lem_rfl
    exact (Bool.false_ne_true (eq.symm.trans h)).elim
  · intro k e
    cases Option.some.inj (e.symm.trans has)
    constructor
    · intro arg bs alt
      rw [sole δ arg, hit]
      lem_rfl
    · intro h x miss bs alt
      rw [off δ x miss]
      lem_rfl

private def value := q.constant τ has win.site.through.hom zero M law width
private def clauses : List (Pattern.Clause M ls L.carrier .bool) :=
  [⟨value.pat, .nil, .bool true⟩, ⟨.wild, .nil, .bool false⟩]
private def arg : Term b.world.frag ls.ctx L.carrier := (show ls.ctx 0 = L.carrier by lem_rfl) ▸ .var (Γ := ls.ctx) 0
private def yes (i : Fin q.paths.length) : Term b.world.frag ls.ctx (L.branch .bool i) :=
  (show (Ty.bool : Ty 0) = L.branch .bool i by rw [only i]; lem_rfl) ▸ .bool true
private def no : Layout.Default q.exhaustive (Term b.world.frag ls.ctx .bool) := fun _ => .bool false

private theorem order : win.Branches τ yes no clauses := by
  intro δ ρ
  constructor
  · intro a
    erw [sole δ a, hit]
    refine ⟨0, ?_⟩
    have y : L.applyBranch δ (fun j => (yes j).eval M δ ρ) (unit δ) = true := by lem_rfl
    erw [y]
    refine Pattern.First.hit (σ := ρ) ?_
    exact ⟨flag δ true, ⟨by lem_rfl, rfl⟩, rfl⟩
  · intro _ x miss
    rw [off δ x miss]
    refine ⟨1, .skip ?_ ?_⟩
    swap
    · refine Pattern.First.hit (σ := ρ) ?_
      rfl
    rintro ⟨_, _, ⟨neq, _⟩, _⟩
    have val : value.value.value M δ = flag δ true := by lem_rfl
    have neq := neq.trans val
    exact (show flag δ false ≠ flag δ true by lem_show (false ≠ true); decide) neq

/-- A well-typed substitution can still destroy the wildcard row. -/
private theorem changed_default : ¬win.Branches τ yes (fun _ => .bool true) clauses := by
  intro changed
  let δ : TyEnv 0 := Fin.elim0
  let ρ : Env δ ls.ctx := Fin.cases false (fun i => i.elim0)
  have missing : flag δ false ∉ Set.range (q.make τ prev δ) := by
    rintro ⟨a, e⟩
    rw [sole δ a, hit] at e
    exact (show flag δ true ≠ flag δ false by lem_show (true ≠ false); decide) e
  have h : q.exhaustive = false := by lem_rfl
  obtain ⟨_, first⟩ := (order δ ρ).2 h _ missing
  obtain ⟨_, second⟩ := (changed δ ρ).2 h _ missing
  exact Bool.false_ne_true (Pattern.First.unique δ first second).2

private def imports : Pattern.Linker.Imports b.world.frame :=
  Pattern.Linker.imports (Component.right (a := rules .hol) (b := Pattern.Linker.rules .hol .unit) rfl)
    b.files.extension.rules_eq b.files.extension.types_eq

private theorem payload (i : Fin q.paths.length) : q.payloadType τ i = .bool := by
  rw [only i]; lem_rfl

private abbrev base : Pattern.Resolver M 0 := imports.resolver ns []
private theorem fields (i : Fin q.paths.length) (δ : TyEnv 0) : q.Realizes τ prev δ (q.payloadType τ i) :=
  (payload i).symm ▸ law δ
private def miss (i : Fin q.paths.length) : Pattern.Op b.world.frag L.carrier (q.payloadType τ i) :=
  fun {_} {_} _ => (payload i).symm ▸ .bool false

private def resolver : Pattern.Resolver M 0 := win.resolver τ has base law fields miss

private def first := (use.2[0]'(by decide +kernel)).1
private def other := (use.2[1]'(by decide +kernel)).1
private def spelling := match first.val with | .app path _ => path | _ => boolPath

private def req : Request := ⟨spelling, ["Flags", "yes"], 0⟩
private theorem loc : c.requests.find? (fun x => decide (x.path = spelling)) = some req := by
  have e : c.requests = [req] := by lem_rfl
  simp [e, req]

private def named := win.head τ has base law fields miss req (List.mem_of_find?_eq_some loc)
private theorem found : resolver.head? spelling = some named := win.selected_head τ has base law fields miss loc
private theorem ctor : named.instantiate L.carrier = some (.constant value) := by
  refine (win.specialize τ has base law fields miss req (List.mem_of_find?_eq_some loc)).trans ?_
  rw [only (win.member req _).val]
  lem_rfl

/-- Registration alone leaves this bare occurrence a variable. -/
private theorem binderWithoutView :
    base.resolve ls first L.carrier = .ok ⟨.bind "yes", by simp [Pattern.Pat.Linear, Pattern.Pat.scope]⟩ := by
  have shape : first = ⟨first.span, .app spelling []⟩ := by lem_rfl
  unfold Pattern.Resolver.resolve
  erw [shape, Pattern.Resolver.check]
  lem_rfl

private theorem readFirst : resolver.resolve ls first L.carrier = .ok ⟨value.pat, .nil⟩ := by
  have shape : first = ⟨first.span, .app spelling []⟩ := by lem_rfl
  unfold Pattern.Resolver.resolve
  rw [shape, Pattern.Resolver.check]
  simp only [List.map_nil, Pattern.Resolver.application, found,
    show (ls.lookup spelling.root.val).isSome = false by lem_rfl, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
    show named.arity = 0 by rfl, List.length_nil, beq_self_eq_true, ctor]
  lem_rfl

private theorem readOther : resolver.resolve ls other L.carrier = .ok ⟨.wild, .nil⟩ := by
  have shape : other = ⟨other.span, .wild⟩ := by lem_rfl
  unfold Pattern.Resolver.resolve
  rw [shape, Pattern.Resolver.check]
  lem_rfl

private theorem align : Pattern.Linker.Aligned (ps := []) resolver use.2 clauses := by
  refine ⟨by lem_rfl, ?_⟩
  intro i a eq
  have len : i < 2 := by
    have := (List.getElem?_eq_some_iff.mp eq).1
    simpa only [clauses, List.length_cons, List.length_nil] using this
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> cases Option.some.inj eq
  · exact ⟨(use.2[0]'(by decide +kernel)).1, (use.2[0]'(by decide +kernel)).2, by lem_rfl, readFirst⟩
  · exact ⟨(use.2[1]'(by decide +kernel)).1, (use.2[1]'(by decide +kernel)).2, by lem_rfl, readOther⟩

private def bodies := Pattern.Linker.child (ps := []) ls use.1 arg :: Pattern.Linker.bodies use.2 clauses
private theorem inputs : ∀ x ∈ bodies, Pattern.Linker.Justified b.world ns x := by
  have len : bodies.length = 3 := by lem_rfl
  rintro x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have small : i < 3 := len ▸ hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
  · let id : Surface.Path := match use.1.val with | .ident id => id | _ => boolPath
    lem_show (Lowers b.world ns [] ["b"] ls.ctx (.ident id) (ls.ctx 0) (.var 0))
    exact Lowers.var (p := id) (by lem_rfl) (by lem_rfl)
  · lem_show (Lowers b.world ns [] ["b"] ls.ctx (.lit (.bool true)) .bool (.bool true))
    exact Lowers.bool
  · lem_show (Lowers b.world ns [] ["b"] ls.ctx (.lit (.bool false)) .bool (.bool false))
    exact Lowers.bool

private def checked : Pattern.Linker.ResultStep (ps := []) resolver ns ls (.cases (some use.1) use.2) :=
  win.step (ps := []) τ has arg (base := base) (tests := law) (fields := fields) (unused := miss)
    align ((Pattern.TupleArity.consistent_iff _).mp (by lem_rfl)) inputs law order

private def regular := (Pattern.compile resolver.data arg (.bool false) clauses).value

open Development.Target
open Silmaril.Inst (Comorphism)
universe U V
variable {B : Silmaril.Inst.Institution.{U, V, 0, 0, 1}} {f : Comorphism Core.institution B}
    (E : EquationCompiler f)

private def Agreement : Prop :=
  ∃ X : B.Mod (f.sig b.world.frag), E.Solves b.files.extension X ∧
    (B.I.obj _).Sat X (E.emit regular checked.term)

private theorem agreement (cover : f.ModelExpansive) : Agreement E := by
  obtain ⟨X, eq⟩ := cover _ (Development.runtime b.world)
  change f.mod _ X = Development.runtime b.world at eq
  refine ⟨X, ((E.runtime_iff b X).mp eq).1, ?_⟩
  have table : (f.mod _ X).reduct (Hom.id _) = Development.runtime b.world := eq
  have h := win.agree_after τ has arg (Hom.id _) E X table resolver.data (.bool false) order law
  rw [Term.map_id, Term.map_id] at h
  exact h

private theorem holModel (W : HOL4.FromLem.Family.Supply) : Agreement (hol4 W) :=
  agreement _ (HOL4.FromLem.Family.lower_modelExpansive W)

/-- Arity is checked after selection. Removing the wide family masks
the default on HOL4. A bare head shadowed by a local is a binder. -/
private def controls : Bool := Id.run do
  let some (env, path, _, wide) := (uses b)[1]? | return false
  let .ok demand := column env ["b"] path (wide.map Prod.fst) | return false
  let hist := CrossTarget.Scheduled.sites b.files
  let .ok none := choose demand .hol (z := b.world) [] | return false
  let .error _ := choose demand .hol [win.site] | return false
  let .error _ := chooseAt c .hol [] hist | return false
  let .ok (some late) := chooseAt c .hol (hist.take 1) (hist.drop 1) | return false
  let .ok (some old) := choose c .hol hist.reverse | return false
  let some (u, _) := use.2.head? | return false
  let .app key [] := u.val | return false
  let wild : Surface.Pattern := ⟨u.span, .wild⟩
  let .ok extra := column ns [] boolPath [{u with val := .app key [wild]}] | return false
  let .error _ := linked extra .hol b | return false
  let bare := (q.paths.get zero)
  return late.checked.family.eliminator == some ["Flags","single"] &&
    old.checked.family.eliminator == some ["Flags","both"] &&
    !(column ns [] boolPath [wild]).isOk &&
    (column win.site.scope.visible [] boolPath [⟨u.span, .app bare []⟩]).isOk &&
    !(column win.site.scope.visible [bare.root.val] boolPath [⟨u.span, .app bare []⟩]).isOk

private theorem rejects : controls := by lem_rfl

public def oracleInputs : List (String × String) :=
  ((fun {ss} (_ : Shallow.Parsed ss) => ss) files) ++ ((fun {ss} (_ : Shallow.Parsed ss) => ss) client)

run_elab do
  for n in [``latest_iff, ``latest_append, ``default_iff, ``chooseAt_iff, ``winner_iff, ``recognized_iff,
      ``considered, ``Column.request_origin, ``Winner.recognized, ``Winner.origin, ``Winner.unique_site,
      ``Winner.lookup_member, ``Winner.untouched, ``Winner.selected_head, ``Winner.specialize, ``Winner.head_arity,
      ``Winner.step, ``Winner.covers, ``Winner.first_iff, ``Winner.compile_eq, ``Winner.target_iff, ``Winner.agree_after,
      ``bothTargets, ``holModel, ``IsabelleChoice.model, ``changed_default, ``binderWithoutView, ``rejects] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {n}"

end Silmaril.Logic.Lem.Directives.Family.Priority.Tests
