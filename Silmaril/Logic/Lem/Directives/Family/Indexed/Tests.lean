module

import Silmaril.Logic.Lem.Directives.Family.Indexed.Thms
import Silmaril.Logic.Lem.Directives.Family.Indexed.Named.Tests
import all Silmaril.Logic.Lem.Shallow.Standard
meta import Lean.Util.CollectAxioms

/-! # The indexed box split and a dictionary that destroys separation -/

namespace Silmaril.Logic.Lem.Directives.Family.Indexed.Tests
open Core Elaboration
open scoped Shallow

set_option maxRecDepth 65536

private def box := lem_files% [
  "box.lem" => "type box ''n = | Box of vector bool ''n
declare {hol; isabelle} pattern_match exhaustive box ''n = [Box]"]

private def test := lem_files% [
  "test.lem" => "class (Test 'a)
  val test : 'a -> 'a
end
type box 'a = Box of 'a
val wrap : forall 'a. Test 'a => 'a -> box 'a
let wrap x = Box (test x)
declare {hol; isabelle} pattern_match exhaustive box 'a = [wrap]"]

private def mixed := lem_files% ["mixed.lem" => "class (Test 'a)
  val test : 'a -> 'a
end
type box ''n 'a = Box of 'a * vector 'a ''n
val wrap : forall 'a ''n. Test 'a => 'a -> vector 'a ''n -> box ''n 'a
let wrap x y = Box (test x) y
declare {hol; isabelle} pattern_match exhaustive box ''n 'a = [wrap]"]

private def restricted := lem_files% ["restricted.lem" => "type box ''n = | Box of vector bool ''n
val wrap : forall ''n. ''n >= 1 => vector bool ''n -> box ''n
let wrap x = Box x
declare {hol; isabelle} pattern_match exhaustive box ''n = [wrap]"]

private def combined {t} (p : Standard.Prepared t) := extend p.adapter p.classes p.qualifiedPart
private def inventory {t} (p : Standard.Prepared t) {w : World}
    (hr : w.rules = some (p.rules.union (rules t) rfl)) :=
  let lhs := Component.left (D := p.types) (show p.rules.target = (rules t).target from rfl)
  Numeric.Adapter.Constrained.site (p.classes.trans lhs) (p.qualifiedPart.trans lhs) hr

private def run (t : Surface.Target) (fs : List Surface.File) : Check (List (Key × Nat)) :=
  match Standard.prepare t fs with
  | .error e => .error e
  | .ok p =>
    match linkFilesWith _ _ (combined p).hooks fs with
    | .error e => .error e
    | .ok b =>
      let i := inventory p b.files.extension.rules_eq
      .ok ((CrossTarget.Scheduled.sites b.files).flatMap fun s =>
        ((check t (prior i s) s.scope.visible s.decl.span s.decl.val).toOption.map (·.signatures)).getD [])

private theorem bothTargets :
    run .hol box.val = .ok [(["Box","Box"], 1)] ∧ run .isabelle box.val = .ok [(["Box","Box"], 1)] ∧
    run .hol test.val = .ok [(["Test","wrap"], 1)] ∧ run .isabelle test.val = .ok [(["Test","wrap"], 1)] := by
  exact ⟨by lem_rfl, by lem_rfl, by lem_rfl, by lem_rfl⟩

private theorem ranges :
    run .isabelle mixed.val = .ok [(["Mixed","wrap"], 2)] ∧ run .hol mixed.val = .ok [(["Mixed","wrap"], 2)] ∧
    (run .isabelle restricted.val).isOk = false ∧ (run .hol restricted.val).isOk = false := by
  exact ⟨by lem_rfl, by lem_rfl, by lem_rfl, by lem_rfl⟩

private def boxcase := lem_files% ["boxcase.lem" => "type box ''n = Box of vector bool ''n
val miss : forall ''n 'r. box ''n -> (vector bool ''n -> 'r) -> 'r -> 'r
let miss b f alt = alt
declare {hol; isabelle} pattern_match inexhaustive box ''n = [Box] miss"]

private def wrongcase := lem_files% ["wrongcase.lem" => "type box ''n = Box of vector bool ''n
val wrong : forall ''n 'r. box ''n -> (vector bool 0 -> 'r) -> 'r -> 'r
let wrong b f alt = alt
declare {hol; isabelle} pattern_match inexhaustive box ''n = [Box] wrong"]

private def wrongWidth (t : Surface.Target) : Bool :=
  match run t wrongcase.val with
  | .error d => d.message == "case function does not match the ordered constructor fields"
  | .ok _ => false

/-- A well-typed function returning the default still owes its hit equation.
Changing the callback's width to zero fails the generic type check. -/
private theorem namedBox :
    run .hol boxcase.val = .ok [(["Boxcase","Box"], 1)] ∧
    run .isabelle boxcase.val = .ok [(["Boxcase","Box"], 1)] ∧ wrongWidth .hol ∧ wrongWidth .isabelle := by
  exact ⟨by lem_rfl, by lem_rfl, by lem_rfl, by lem_rfl⟩

private def path (owner name : String) : Surface.Path := ⟨⟨default, owner⟩, [⟨default, name⟩]⟩
private def pattern (owner name : String) : Surface.Pattern := ⟨default, .app (path owner name) [⟨default, .wild⟩]⟩

/-- One tag with one field carries exactly the value of that field. -/
private def oneField (a : Fin 1 → Type) : a 0 ≃ ((i : Fin 1) → a i) where
  toFun x := consArg x fun i => i.elim0
  invFun f := f 0
  left_inv _ := rfl
  right_inv f := by funext i; rw [Fin.eq_zero i]; rfl

private def oneTag {k : Nat} (small : k = 1) (a : Fin k → Type) (tag : Fin k) :
    a tag ≃ Sigma a :=
  letI : Unique (Fin k) := ⟨⟨tag⟩, fun _ => Fin.ext (by omega)⟩
  (Equiv.uniqueSigma a).symm

private def one {k : Nat} {X : Type} (A : Fin k → Type) (tag : Fin k) (B : Fin 1 → Type)
    (h : k = 1) (eq : A tag = ((j : Fin 1) → B j)) (arg : B 0 = X) : X ≃ Sigma A :=
  (((Equiv.cast arg.symm).trans (oneField B)).trans (Equiv.cast eq.symm)).trans (oneTag h A tag)

namespace Sized
private def plan := (lem_prepare% .hol box.val).val
private def linked := lem_link% box with _ plan.types (combined plan).hooks
private abbrev b := linked.development
private def cut := inventory plan b.files.extension.rules_eq
private abbrev ls : Pattern.Locals 0 := []
private def col := (Priority.column (publicNames b.exports) (ls.map Prod.fst)
  (path "Box" "box") [pattern "Box" "Box"]).toOption.get (by lem_rfl)
private def win := (choose col .hol cut (CrossTarget.Scheduled.sites b.files)).toOption.get (by lem_rfl)
private def ν (n : Nat) : Numeric.Assignment win.registered.params.sizes.length := fun _ => n
private def σ : Fin win.registered.params.types.length → Ty 0 := fun _ => .bool
private def use (n : Nat) := (win.use? (l := ls) (ν n) σ).get (by lem_rfl)
private abbrev L (n : Nat) := win.layout (l := ls) (ν n) σ
private def tag : Fin win.registered.paths.length := ⟨0, by decide +kernel⟩

private def f := plan.groups.families[0]'(by decide +kernel)
private theorem mem : f ∈ plan.groups.families := List.getElem_mem ..
private def index : f.schema.header.Index := ⟨0, by decide +kernel⟩
private def δ₀ : TyEnv f.schema.header.params := fun _ => ⟨Bool, false⟩
private def μ (n : Nat) : Datatype.Sizes f.schema.header.lengths := fun _ => n
private noncomputable def view (n : Nat) :=
  @Datatype.Group.Realizes.out f.schema.header f.schema.group plan.groups.types
    (plan.groups.realizes f mem) (μ n) δ₀ index
local instance : TypeModel := b.world.types

private theorem carrier (n : Nat) :
    Val Fin.elim0 (L n).carrier = @Val _ plan.groups.types δ₀ (f.schema.header.self (μ n) index) := by lem_rfl

private def tag' : f.schema.group.Tag index := ⟨0, by decide +kernel⟩

private noncomputable def fields (n : Nat) (j : Fin 1) :=
  @Val _ b.world.types Fin.elim0 ((L n).fields tag (j.cast (by lem_rfl)))

private abbrev F (n : Nat) (j : Fin win.registered.paths.length) :=
  @Curried.Args _ b.world.types _ Fin.elim0 ((L n).fields j)
private theorem fieldsEq (n : Nat) : F n tag = ((j : Fin 1) → fields n j) := by lem_rfl
private theorem fieldEq (n : Nat) : fields n 0 = (Fin n → Bool) := by lem_rfl

private noncomputable def payload (n : Nat) :=
  one (F n) tag (fields n) (by lem_rfl) (fieldsEq n) (fieldEq n)

private noncomputable def native (n : Nat) (j : Fin 1) :=
  @Val _ plan.groups.types δ₀ (f.schema.group.args (μ n) index tag' (j.cast (by lem_rfl)))

private abbrev G (n : Nat) (j : f.schema.group.Tag index) :=
  @Curried.Args _ plan.groups.types _ δ₀ (f.schema.group.args (μ n) index j)
private theorem nativeEq (n : Nat) : G n tag' = ((j : Fin 1) → native n j) := by lem_rfl
private theorem argEq (n : Nat) : native n 0 = (Fin n → Bool) := by lem_rfl

private noncomputable def boxValue (n : Nat) :=
  ((one (G n) tag' (native n) (by lem_rfl) (nativeEq n) (argEq n)).trans (view n).symm).trans
    (Equiv.cast (carrier n).symm)

private noncomputable def make (n : Nat) := (use n).make b.world.runtime Fin.elim0 fun j => j.elim0

/-- Compare the registered function to the datatype constructor at
the substitutions computed from its result, before changing coordinates. -/
private noncomputable def actual (n : Nat) :=
  ((use n).dicts tag).meaning b.world.runtime Fin.elim0 (fun j => j.elim0)
private noncomputable def size (n : Nat) : Datatype.Sizes f.schema.header.lengths :=
  cast (show Numeric.Assignment (win.registered.members tag).origin.profile.lengths = _ by lem_rfl)
    ((win.registered.members tag).sizes (ν n))
private noncomputable def args (n : Nat) : Fin f.schema.header.params → Ty 0 :=
  cast (show (Fin (win.registered.members tag).origin.profile.arity → Ty 0) = _ by lem_rfl)
    ((win.registered.members tag).types (ν n) σ)
private noncomputable def env (n : Nat) : TyEnv f.schema.header.params :=
  fun j => @Ty.denote 0 b.world.types Fin.elim0 (args n j)

private noncomputable def direct (v : Datatype.Sizes f.schema.header.lengths) (t : TyEnv f.schema.header.params) :=
  @Curried.curry _ plan.groups.types t _ _ _ ((plan.groups.realizes f mem).make v t index tag')
private theorem sizeEq (n : Nat) : size n = μ n := by
  funext j
  have len : f.schema.header.lengths = 1 := by lem_rfl
  have e : j = ⟨0, by omega⟩ := Fin.ext (by omega)
  rw [e]; lem_rfl
private theorem envEq (n : Nat) : env n = δ₀ := by
  funext j
  have len : f.schema.header.params = 0 := by lem_rfl
  exact (j.cast len).elim0

private theorem atActual (n : Nat) : HEq (actual n) (direct (size n) (env n)) := by
  lem_show (HEq (direct (size n) (env n)) (direct (size n) (env n)))
  exact HEq.rfl

private theorem same (v v' : Datatype.Sizes f.schema.header.lengths) (t t' : TyEnv f.schema.header.params)
    (hs : v = v') (he : t = t') : HEq (direct v t) (direct v' t') := by cases hs; cases he; rfl

private noncomputable def arrow (n : Nat) :=
  cast (congrArg (@Val _ b.world.types Fin.elim0) (win.typed (l := ls) (ν n) σ tag)) (actual n)

private theorem asArrow (n : Nat) : HEq (fun x => make n (payload n x)) (arrow n) := by
  lem_show (HEq (arrow n) (arrow n))
  exact HEq.rfl
private theorem asBox (n : Nat) : HEq (direct (μ n) δ₀) (fun x => boxValue n x) := by
  lem_show (HEq (fun x => boxValue n x) (fun x => boxValue n x))
  exact HEq.rfl

/-- Packing an arbitrary vector as the registered field and applying
the winning constructor is the inverse of the datatype view. -/
private theorem agree (n : Nat) : make n ∘ payload n = (boxValue n : _ → _) := by
  have eq : HEq (arrow n) (actual n) := cast_heq _ _
  exact eq_of_heq ((asArrow n).trans (eq.trans ((atActual n).trans
    ((same _ _ _ _ (sizeEq n) (envEq n)).trans (asBox n)))))

private theorem bijective {A B C : Type} (e : A ≃ B) (g : A ≃ C) (h : B → C)
    (eq : h ∘ e = g) : Function.Bijective h :=
  (Function.Bijective.of_comp_iff h e.bijective).mp (eq.symm ▸ g.bijective)

private theorem separation (n : Nat) : (L n).Separates Fin.elim0 (make n) := by
  have bi := bijective (payload n) (boxValue n) (make n) (agree n)
  exact ⟨bi.1, fun _ => bi.2⟩

/-- At every width the declared split has exactly one result, even for
higher-order callbacks. Exhaustiveness follows from the datatype view. -/
private theorem split (n : Nat) (x : Val Fin.elim0 (L n).carrier) (r : Ty 0)
    (bs : (L n).Branches (D := b.world.types) Fin.elim0 r) (alt : Layout.Default (L n).exhaustive (Val Fin.elim0 r)) :
    ∃! y, (L n).Result Fin.elim0 (make n) x bs alt y :=
  (L n).unique_result Fin.elim0 _ (separation n) x bs alt

end Sized

namespace Qualified
private def plan := (lem_prepare% .isabelle test.val).val
private def linked := lem_link% test with _ plan.types (combined plan).hooks
private abbrev b := linked.development
private def cut := inventory plan b.files.extension.rules_eq
private def goal : Classes.Requirement 1 := ⟨⟨["Test","Test"], [("test", .arr (.param 0) (.param 0))], false⟩, 0⟩
private abbrev ls : Pattern.Locals 1 := [(Classes.Adapter.dictionaryName goal, goal.goal.dict)]
private def col := (Priority.column (publicNames b.exports) (ls.map Prod.fst)
  (path "Test" "box") [pattern "Test" "wrap"]).toOption.get (by lem_rfl)
private def win := (choose col .isabelle cut (CrossTarget.Scheduled.sites b.files)).toOption.get (by lem_rfl)
private def ν : Numeric.Assignment win.registered.params.sizes.length := fun _ => 0
private def σ : Fin win.registered.params.types.length → Ty 1 := fun _ => .param 0
private def use : win.Use (l := ls) ν σ := (win.use? (l := ls) ν σ).get (by lem_rfl)
private abbrev L := win.layout (l := ls) ν σ
private def tag : Fin win.registered.paths.length := ⟨0, by decide +kernel⟩
private def slot : Fin (L.count tag) := ⟨0, by decide +kernel⟩
/-- A second written field cannot supply the hidden dictionary. -/
private def twoFields :=
  (Priority.column (publicNames b.exports) (ls.map Prod.fst) (path "Test" "box")
    [⟨default, .app (path "Test" "wrap") [⟨default, .wild⟩, ⟨default, .wild⟩]⟩]).toOption.get (by lem_rfl)

private theorem wrongArity : (choose twoFields .isabelle cut (CrossTarget.Scheduled.sites b.files)).isOk = false := by
  lem_rfl

private theorem missing : (win.use? (l := ls) ν (fun _ => Ty.bool)).isNone = true := by lem_rfl

private def δ : TyEnv 1 := fun _ => ⟨Bool, false⟩
private def ρ (h : Bool → Bool) : @Env _ _ b.world.types δ ls.ctx := Fin.cases (h, false) fun j => j.elim0
private theorem field (j : Fin (L.count tag)) : @Val _ b.world.types δ (L.fields tag j) = Bool := by
  have len : L.count tag = 1 := by lem_rfl
  have eq : j = slot := Fin.ext (by omega)
  rw [eq]; lem_rfl

attribute [local irreducible] win linked plan

private noncomputable def payload (v : Bool) : L.Payload (D := b.world.types) δ :=
  ⟨tag, fun j => cast (field j).symm v⟩
private noncomputable def make (d : Bool → Bool) : L.Payload (D := b.world.types) δ → @Val _ b.world.types δ L.carrier :=
  use.make b.world.runtime δ (ρ d)

private theorem collapsed : ¬L.Separates δ (make (fun _ => false)) := by
  intro ok
  have collision : make (fun _ => false) (payload true) = make (fun _ => false) (payload false) := by lem_rfl
  have eq := ok.1 collision
  have e := congrFun (eq_of_heq (Sigma.mk.inj eq).2) slot
  exact Bool.noConfusion ((Equiv.cast (field slot).symm).injective e)
end Qualified

private def inputs {ss : Sources} (_ : Shallow.Parsed ss) := ss

public def oracleInputs : List (String × String) :=
  inputs box ++ inputs test ++ inputs mixed ++ inputs restricted ++
    inputs boxcase ++ inputs wrongcase ++ Named.Tests.oracleInputs

run_elab do
  for n in [``Member.typed, ``Winner.origin, ``Winner.newest, ``Winner.requested, ``sized_after,
      ``Winner.Use.step, ``Winner.Use.covers, ``Winner.Use.eval_ctor, ``Winner.Use.first_iff,
      ``Winner.Use.compile_iff, ``Winner.Use.target_iff, ``bothTargets, ``ranges, ``namedBox, ``Sized.split,
      ``Qualified.wrongArity, ``Qualified.missing, ``Qualified.collapsed] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {n}"

end Silmaril.Logic.Lem.Directives.Family.Indexed.Tests
