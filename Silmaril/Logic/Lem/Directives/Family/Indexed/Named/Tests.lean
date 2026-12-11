module

import Silmaril.Logic.Lem.Directives.Family.Indexed.Thms
import all Silmaril.Logic.Lem.Shallow.Notation
meta import Lean.Util.CollectAxioms

/-! # Competing case functions and a class constraint on the result -/

namespace Silmaril.Logic.Lem.Directives.Family.Indexed.Named.Tests
open Core Elaboration
open scoped Shallow

set_option maxRecDepth 65536

private def choice := lem_files% ["choice.lem" => "class (Test 'a)
  val test : 'a -> 'a
end
val pack : forall 'a ''n. vector 'a ''n -> vector 'a ''n
let pack v = v
val foldVec : forall 'a ''n 'r. vector 'a ''n -> (vector 'a ''n -> 'r) -> 'r
let foldVec b f = f b
val altVec : forall 'r 'a ''n. Test 'r => vector 'a ''n -> (vector 'a ''n -> 'r) -> 'r -> 'r
let altVec b f other = test (f b)
declare {hol; isabelle} pattern_match exhaustive vector 'a ''n = [pack] foldVec
declare {hol} pattern_match inexhaustive vector 'a ''n = [pack] altVec"]

private def choosecase := lem_files% ["choosecase.lem" => "open import Choice
val observe : forall 'r. Test 'r => vector bool 2 -> 'r -> 'r
let observe (altVec : vector bool 2) (v : 'r) = match altVec with Choice.pack _ -> test v | _ -> v end"]

private abbrev D := Numeric.Vector.types TypeModel.unit
private abbrev policy t := Numeric.Adapter.Constrained.combined t .unit
private theorem forMixed (t) : ((Numeric.Adapter.rules t .unit).union (Classes.Adapter.rules t) rfl).target =
    (Numeric.Adapter.Constrained.rules t .unit).target := rfl
private def classes (t) : Component (Classes.Adapter.rules t) (policy t) D :=
  let h : (Numeric.Adapter.rules t .unit).target = (Classes.Adapter.rules t).target := rfl
  (Component.right h).trans (.left (forMixed t))
private def numeric (t) : Component (Numeric.Adapter.Constrained.rules t .unit) (policy t) D := .right (forMixed t)
private def ext (t) := extend (Numeric.Adapter.Constrained.adapter t .unit) (classes t) (numeric t)
private def site {t} {w : World} (hr : w.rules = some ((policy t).union (rules t) rfl)) :=
  let lhs := Component.left (D := D) (show (policy t).target = (rules t).target from rfl)
  Numeric.Adapter.Constrained.site ((classes t).trans lhs) ((numeric t).trans lhs) hr

private def goal : Classes.Requirement 1 := ⟨⟨["Choice","Test"], [("test", .arr (.param 0) (.param 0))], false⟩, 0⟩

private structure Query where
  ns : Namespace
  ty : Surface.Path
  locals : Pattern.Locals 1
  rows : Pattern.Expression.Rows

/-- Read the original qualified occurrence and both annotated binders
after the import. The first binder shadows the case function's name. -/
private def occurrence {t reg w fs} (b : Build t reg w fs)
    (cut : Numeric.Adapter.Constrained.Site b.world) : Option Query := do
  let f := choosecase.val[0]'(by decide +kernel)
  let init := fileScope b.exports b.world f "Choosecase"
  let jobs ← (layoutWith (ext t).hooks.plan t (origin f) 100 init f.decls).toOption
  let [.install sp ⟨_, .spec nm _ sig⟩ _, .install s ⟨_, .value (.plain _ binding)⟩ _] := jobs.val.2 | none
  let (name, ⟨_, .lambda [x,y] ⟨_, .cases (some _) rows⟩⟩) ← bindingRhs binding | none
  guard (name.val == nm.val)
  let header ← (Classes.Source.signatureIn sp.visible (cut.lookup sp.visible) 100 sig).toOption
  if eq : header.sig.params = ["r"] then
    let [req] := cast (congrArg (fun ps => List (Classes.Requirement ps.length)) eq) header.needs | none
    let (_, some ⟨_, .app path _⟩) ← simple x | none
    let a ← (domainIn s.visible 32 ["r"] x none).toOption
    let v ← (domainIn s.visible 32 ["r"] y none).toOption
    return ⟨s.visible, path, [v.val, a.val, (Classes.Adapter.dictionaryName req, req.goal.dict)], rows⟩
  else none

private def linked := lem_link% choice with _ D (ext .hol).hooks
private abbrev b := linked.development
private def cut := site b.files.extension.rules_eq
private def q := (occurrence b cut).get (by lem_rfl)
private abbrev ls := q.locals
private def col := (Priority.column q.ns (ls.map Prod.fst) q.ty (q.rows.map Prod.fst)).toOption.get (by lem_rfl)
private def win := (choose col .hol cut (CrossTarget.Scheduled.sites b.files)).toOption.get (by lem_rfl)
private def ν : Numeric.Assignment win.registered.params.sizes.length := fun _ => 2
private def σ : Fin win.registered.params.types.length → Ty 1 := fun _ => .bool
private def use := (win.use? (l := ls) ν σ).get (by lem_rfl)
private def op := (use.named? (.param 0)).get (by lem_rfl)
private abbrev L := win.layout (l := ls) ν σ
private theorem frozen : (win.registered.caseFn op.path op.has).key = ["Choice","altVec"] ∧
    L.exhaustive = false ∧ (use.named? .bool).isNone = true := by
  exact ⟨by lem_rfl, by lem_rfl, by lem_rfl⟩

private def tag : Fin win.registered.paths.length := ⟨0, by decide +kernel⟩
attribute [local irreducible] q win linked
local instance : TypeModel := b.world.types
private noncomputable abbrev M := b.world.runtime
private abbrev r : Ty 1 := .param 0
private def δ : TyEnv 1 := fun _ => ⟨Bool, false⟩

private def locals : Pattern.Locals 1 :=
  [("v",r), ("altVec", L.carrier), (Classes.Adapter.dictionaryName goal, goal.goal.dict)]
private theorem localsEq : ls = locals := by lem_rfl
private noncomputable def ρ (h : Bool → Bool) : Env δ ls.ctx :=
  localsEq.symm ▸ (show Env δ locals.ctx from
    consArg true (consArg (L.carrier.denote δ).point (consArg (h, false) fun j => j.elim0)))

private theorem sole (j : Fin win.registered.paths.length) : j = tag := by
  have h : win.registered.paths.length = 1 := by lem_rfl
  exact Fin.ext (by omega)

private abbrev X := Val δ L.carrier
private def slot : Fin (L.count tag) := ⟨0, by decide +kernel⟩
private noncomputable def make (h : Bool → Bool) : L.Payload (D := b.world.types) δ → X :=
  use.make M δ (ρ h)
private noncomputable def split (h : Bool → Bool) : Val δ (L.caseType r) :=
  op.meaning M δ (ρ h)

private theorem index (j : Fin (L.count tag)) : j = slot := by
  have h : L.count tag = 1 := by lem_rfl
  exact Fin.ext (by omega)
private theorem field (j : Fin (L.count tag)) : Val δ (L.fields tag j) = X := by
  rw [index j]; lem_rfl

private noncomputable def payload (x : X) : L.Payload (D := b.world.types) δ :=
  ⟨tag, fun j => cast (field j).symm x⟩

private theorem makeEq (h : Bool → Bool) (xs : Curried.Args δ (L.fields tag)) :
    make h ⟨tag,xs⟩ = cast (field slot) (xs slot) := by lem_rfl

private theorem bijective (h : Bool → Bool) : Function.Bijective (make h) := by
  constructor
  · rintro ⟨j,xs⟩ ⟨k,ys⟩ eq
    cases sole j; cases sole k
    rw [makeEq, makeEq] at eq
    apply congrArg (fun vs => (⟨tag, vs⟩ : L.Payload (D := b.world.types) δ))
    funext t
    rw [index t]
    exact (Equiv.cast (field slot)).injective eq
  · exact fun x => ⟨payload x, by lem_rfl⟩

private theorem oneCase {A : Type} {B : A → Type} (j : A) (eq : ∀ i, i = j)
    (P : Sigma B → Prop) (h : ∀ v, P ⟨j,v⟩) : ∀ p, P p := by
  rintro ⟨i,v⟩; cases eq i; exact h v

/-- The case function applies the result-class method *after* the callback. -/
private theorem hits (h : Bool → Bool) (arg : L.Payload (D := b.world.types) δ)
    (bs : L.Branches (D := b.world.types) δ r) (alt : Layout.Default L.exhaustive (Val δ r)) :
    L.run δ (split h) (make h arg) bs alt = h (L.applyBranch δ bs arg) := by
  exact oneCase tag sole (fun p => L.run δ (split h) (make h p) bs alt = h (L.applyBranch δ bs p))
    (fun _ => by lem_rfl) arg

private theorem law : op.Realizes M δ (ρ id) :=
  ⟨⟨(bijective id).1, fun _ => (bijective id).2⟩, hits id, fun _ x miss => (miss ((bijective id).2 x)).elim⟩

private noncomputable def constant (v : Bool) : L.Branches (D := b.world.types) δ r :=
  fun j => Curried.curry δ (L.fields j) r (fun _ => v)

/-- At this specialisation the case equations hold exactly for the
identity result dictionary, even though every dictionary typechecks. -/
private theorem realizes_iff (h : Bool → Bool) : op.Realizes M δ (ρ h) ↔ h = id := by
  constructor
  · intro ok
    funext v
    let arg := payload (L.carrier.denote δ).point
    have expected : L.applyBranch δ (constant v) arg = v := by lem_rfl
    have hit := ok.2.1 arg (constant v) (fun _ => false)
    exact (congrArg h expected.symm).trans
      ((hits h arg (constant v) (fun _ => false)).symm.trans (hit.trans expected))
  · rintro rfl; exact law

private theorem violates : ¬op.Realizes M δ (ρ (fun _ => false)) :=
  fun ok => Bool.false_ne_true (congrFun ((realizes_iff _).mp ok) true)

private def isa := lem_link% choice with _ D (ext .isabelle).hooks
private def selectedKey {t reg w fs} (b : Build t reg w fs) (cut : Numeric.Adapter.Constrained.Site b.world) : Option Key := do
  let o ← occurrence b cut
  let c ← (Priority.column o.ns (o.locals.map Prod.fst) o.ty (o.rows.map Prod.fst)).toOption
  let .ok w := choose c t cut (CrossTarget.Scheduled.sites b.files) | none
  let u ← w.use? (l := o.locals) (fun _ => 2) (fun _ => .bool)
  guard (w.registered.exhaustive && (u.named? .bool).isSome)
  let op ← u.named? (.param 0)
  return (w.registered.caseFn op.path op.has).key

private theorem plainChoice :
    selectedKey isa.development (site isa.development.files.extension.rules_eq) = some ["Choice","foldVec"] := by lem_rfl

private def inputs {ss : Sources} (_ : Shallow.Parsed ss) := ss

public def oracleInputs : List (String × String) := inputs choice ++ inputs choosecase

run_elab do
  for n in [``Eliminator.typed, ``Winner.Use.Named.step, ``Winner.Use.Named.eval_term, ``Winner.Use.Named.case_iff,
      ``Winner.Use.Named.first_iff, ``Winner.Use.Named.compile_eq, ``Winner.Use.Named.agree_after,
      ``frozen, ``plainChoice, ``realizes_iff, ``violates] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {n}"

end Silmaril.Logic.Lem.Directives.Family.Indexed.Named.Tests
