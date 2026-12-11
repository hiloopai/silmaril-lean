module

import Silmaril.Logic.Lem.Reconstruction.Language.Scopes
import Silmaril.Logic.Lem.Reconstruction.Language.Extras.Implementation
import Silmaril.Logic.Lem.Reconstruction.Language.PatternThms
import Silmaril.Logic.Lem.Reconstruction.Language.DatatypesMeaning
import Silmaril.Logic.Lem.Reconstruction.Language.DatatypesRead
import all Silmaril.Logic.Lem.Datatype.Source.Check
import all Silmaril.Logic.Lem.Datatype.Source.Types.Check
import all Silmaril.Logic.Lem.Shallow.Notation
meta import Lean.Util.CollectAxioms

/-! # Lexical scope of list inputs and constructor bindings -/

namespace Silmaril.Logic.Lem.Reconstruction.Language.ScopeTests
open Core Expression Extras
open Pattern.Linker (scope)
open Pattern.Source (atScope)

private abbrev ns := Elaboration.Namespace.mk [] [] []
private abbrev name : Surface.Name := ⟨default, "x"⟩
private abbrev x : Surface.Expr := ⟨default, .ident ⟨name, []⟩⟩
private abbrev p : Surface.Pattern := ⟨default, .app ⟨name, []⟩ []⟩
private abbrev l : Pattern.Locals 0 := [("x", .list .bool)]
private abbrev outer : Demand := ⟨[], ["x"], (scope l).val, .list .bool, [], false⟩
private abbrev inner : Pattern.Locals 0 := ("x", .bool) :: l

/-- In `[x | forall (x MEM x) | x]`, only the domain refers to the outer list. -/
private abbrev src := Surface.ExprNode.comprehension true x [.list p x] x
private abbrev qs : Fin 3 → Site [] :=
  Fin.cons (atScope l x (.list .bool)) (pairSites inner .bool x x)

private def binding : Patterns.Binds ns [] [] p .bool [("x", .bool)] (l.map Prod.fst) [] :=
  Patterns.Binds.name (.inl (by simp))

private def range : Ranges {} ns [] [] l [] [.list p x] (.collect .bool x x) qs :=
  .list binding (by simp) .collect

private def input : Tree (Store.lookup {}) ns [] (outer.forms {} ns) ["x"] (scope l).val x.val (.list .bool) :=
  .var (i := 0) rfl rfl

private def output : Tree (Store.lookup {}) ns [] (outer.forms {} ns) ["x", "x"] (scope inner).val x.val .bool :=
  .var (i := 0) rfl rfl

private def tree : outer.Tree {} ns src :=
  .form (.inr (.inl (.inr (.inr (.collect (scope l).property (by decide) range)))))
    (Fin.cases input (Fin.cases output (fun _ => output)))

example : outer.Judges {} ns src := Demand.judges_iff.mpr
  ⟨tree, Fin.cases trivial (Fin.cases trivial (fun _ => trivial))⟩

example {D : TypeModel} (I : Language.Inputs D) (M : Valuation D {}) :
    Demand.denote tree I M Fin.elim0 (Env.push (fun i => i.elim0) [true, false, true]) = [true, true] := by
  rfl

section
variable {D : TypeModel} [O : @Pattern.Observations D] {F : Fragment} {M : Model F}

private def inside : Term F (scope inner).val .bool := .var (Γ := (scope inner).val) (0 : Fin 2)
private def outside : Term F (scope l).val (.list .bool) := .var (Γ := (scope l).val) (0 : Fin 1)
private def children : Children F qs := Fin.cases outside (Fin.cases inside (fun _ => inside))

private def guarded : Sugar.Expr M inner (.list .bool) := .guard (.var 0) (.list [.var 0]) (.list [])
private def program : Sugar.Expr M l (.list .bool) := .collect (.var 0) (.bind "x") guarded

theorem lowered (L : Sugar.Library M) (I : Language.Inputs D) (A : Valuation D {}) (xs : List Bool) :
    (program.lower L).eval M Fin.elim0 (Env.push (fun i => i.elim0) xs) =
      Demand.denote tree I A Fin.elim0 (Env.push (fun i => i.elim0) xs) := by
  let ops := (I.ops Fin.elim0).patterns
  let r : Bound M ops (ps := []) (g := {}) (l := l) binding := ⟨.bind "x", .bind _⟩
  have h : range.Implements ops children (program (M := M)) := ⟨r, guarded, rfl, rfl⟩
  exact Ranges.evaluation L (by intros; contradiction) h _

end

private abbrev key := ["Demo", "X"]
private abbrev visible : Elaboration.Namespace := .table ["Demo"] [("X", key)] [] {constructors := [key]}
private abbrev token : Ty 0 := Library.Scalar.atom ["Demo"] "token"
private abbrev store : Store := {values := [(key, ⟨0, token⟩)]}
private abbrev tag : Surface.Name := ⟨default, "X"⟩
private abbrev pat : Surface.Pattern := ⟨default, .app ⟨tag, []⟩ []⟩
private abbrev body : Surface.Expr := ⟨default, .ident ⟨tag, []⟩⟩
private abbrev demand : Demand := ⟨[], [], Fin.elim0, .arr .bool .bool, [], false⟩

/-- Ordinary expression syntax alone permits a spurious Boolean identity. -/
private def capture : demand.Tree store visible (.lambda [pat] body) :=
  .lam (x := "X") (by decide) ⟨tag, none, rfl, rfl, by simp⟩ (.var (i := 0) rfl rfl)

example : demand.Typed store visible (.lambda [pat] body) := Demand.typed_iff.mpr ⟨capture⟩

/-- The guard rejects that reading even in the presence of extra rules. -/
example : ¬ Scoped capture := fun h =>
  Variable.nullary (g := store) (ns := visible) (ls := []) (x := "X") (k := key)
    (by simp) rfl (show store.known key ⟨0, token⟩ from rfl) h.1

run_cmd do
  for n in [``Records.agrees, ``Binders.agrees, ``Records.realizes, ``Binders.realizes,
      ``Ranges.evaluation, ``Lines.evaluation, ``lowered] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext, ``Quot.sound, ``Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {n}"

end Silmaril.Logic.Lem.Reconstruction.Language.ScopeTests

namespace Silmaril.Logic.Lem.Reconstruction.Language.ScopeTests.Box
open Core Elaboration Expression
open Pattern.Linker (scope)
open scoped Shallow

/-- Both readings below are indexed by the *same* kernel-checked
parse, including the location of the unparenthesized function head. -/
private def parsed := lem_files% ["box.lem" => "type box = | Box of bool
let answer = let x = true in let Box x = Box false in x
assert p : answer"]

private abbrev decl := (parsed.val[0]'(by decide)).decls[1]'(by decide)
private abbrev answer := (Whole.operands decl.val)[0]'(by decide)
private abbrev span (i j : Nat) : Surface.Span :=
  ⟨⟨"box.lem", i, 2, i - 24⟩, ⟨"box.lem", j, 2, j - 24⟩⟩
private abbrev name : Surface.Name := ⟨span 58 61, "Box"⟩
private abbrev argName : Surface.Name := ⟨span 62 63, "x"⟩
private abbrev arg : Surface.Pattern := ⟨argName.span, .app ⟨argName, []⟩ []⟩
private abbrev init : Surface.Expr := ⟨span 66 75, .app
  ⟨span 66 69, .ident ⟨⟨span 66 69, "Box"⟩, []⟩⟩ ⟨span 70 75, .lit (.bool false)⟩⟩
private abbrev binding : Surface.Binding Surface.Expr := ⟨.function name [arg], none, init⟩
private abbrev body : Surface.Expr := ⟨span 79 80, .ident ⟨⟨span 79 80, "x"⟩, []⟩⟩
private abbrev key := ["Box", "Box"]

private abbrev before : Scope := { path := ["Box"], visible := Numeric.Source.initial, adapted := true }
private abbrev header := (parsed.val[0]'(by decide)).decls[0]'(by decide)
private abbrev types := match header.val with | .types ds => ds | _ => []
set_option maxRecDepth 20000 in
private def group := (Datatypes.read? {} before types).get (by decide +kernel)
private abbrev ns := (before.install group.pub header.val).visible
private abbrev box : Ty 0 := Library.Scalar.atom ["Box"] "box"
private abbrev store := group.publish
set_option maxRecDepth 20000 in
private theorem known : store.known key ⟨0, [Ty.bool].foldr Ty.arr box⟩ := by
  let d : {d // d ∈ types} := ⟨types[0]'(by decide), .head _⟩
  let t : Ty 0 := (group.ctor d ⟨0, by decide +kernel⟩).binding.body.erase Datatype.Adapter.anchor
  have eq : t = .arr .bool box := by unfold t d; decide +kernel
  exact congrArg (fun u => some (⟨0, u⟩ : Scheme)) eq

private abbrev demand : Demand := ⟨[], [], Fin.elim0, .bool, [], false⟩
private abbrev l : Pattern.Locals 0 := [("x", .bool)]
private def ref : Ref store.frag 0 := ⟨⟨0, .arr .bool box⟩, ⟨key, known⟩, fun _ => .bool⟩
private def rhs {ls} {Γ : Ctx 0 ls.length} (free : ls.finIdxOf? "Box" = none) :
    Tree store.lookup ns [] (demand.forms store ns) ls Γ init.val box :=
  .app (.global (ps := []) (ls := ls) (Γ := Γ) (p := ⟨⟨span 66 69, "Box"⟩, []⟩)
    ref free (.value rfl) (Store.symbol ref.sym)) .bool

/-- The function would be named Box. Its parameter x is out of
scope in the continuation, which would read the outer x. -/
private def spurious : demand.Tree store ns answer.val :=
  .letIn rfl .bool
    (.letIn (binding := binding) (e := body) rfl
      (.lam (a := .bool) (x := "x") (by decide) ⟨argName, none, rfl, rfl, by simp⟩ (rhs rfl))
      (.var (ls := ["Box", "x"]) (i := 1) rfl rfl))

private theorem captures_outer {D : TypeModel} (I : Inputs D) (M : Valuation D store) :
    Demand.denote spurious I M Fin.elim0 (fun i => i.elim0) = true := rfl

private theorem rejected : ¬ Scoped spurious := by
  intro ok
  have bad : some key = none := ok.2.2.1
  cases bad

private theorem registered : Patterns.Constructor ns store.values ⟨name, []⟩ key [.bool] box :=
  ⟨rfl, ⟨_, _, _, rfl⟩, _, .inl known, Fin.elim0, rfl⟩

private def row : Patterns.Binds ns [] [] (Patterns.localBinding ns binding).1 box l ["x"] store.values :=
  ⟨.via (.ctor key box .bool) (.bind "x"),
    .ctor (u := arg) (us := []) (fun _ => .bool) (fun _ => .bind "x") (by decide) registered
      (Fin.cases (.bind (.inl (.head _))) (fun i => i.elim0)), fun _ => rfl, by simp [l]⟩

private def arms : Patterns.Arms ns [] [] l box [((Patterns.localBinding ns binding).1, body)] store.values :=
  ⟨fun _ => l, Fin.cases row (fun i => i.elim0),
    (Pattern.TupleArity.consistent_iff _).mp (by decide +kernel), by simp⟩

private abbrev sites : Fin 2 → Site [] := Fin.cons (Pattern.Source.atScope l init box) (arms.sites .bool)
private def child (i : Fin 2) : Tree store.lookup ns [] (demand.forms store ns)
    (sites i).locals (sites i).ctx (sites i).node (sites i).type :=
  Fin.cases (rhs rfl) (Fin.cases (.var (ls := ["x", "x"]) (i := 0) rfl rfl) (fun i => i.elim0)) i

/-- Row zero introduces a new x. Index zero now refers to the payload. -/
private def destructure : demand.Tree store ns answer.val :=
  .letIn rfl .bool
    (.form (.inl (Patterns.Form.input (scope l).property (.letIn binding body) arms)) child)

private theorem accepted : Scoped destructure :=
  ⟨.inr (.inl rfl), trivial, Fin.cases ⟨trivial, trivial⟩ (Fin.cases trivial (fun i => i.elim0))⟩

example : demand.Judges store ns answer.val := Demand.judges_iff.mpr ⟨destructure, accepted⟩

variable {D : TypeModel} {δ : TyEnv 0} (ops : @Patterns.Ops D 0 δ)

private theorem priority (inj : Function.Injective (ops.make key box .bool))
    (ρ : Env δ l.ctx) (b : Bool) :
    arms.Priority ops ρ (ops.make key box .bool b) 0 (ρ.push (a := .bool) b) := by
  classical
  refine ⟨?_, fun j lt => (Fin.not_lt_zero j lt).elim⟩
  let τ := ρ.push (a := .bool) b
  have hit : ∃ σ, row.tree.Matches ops (ops.make key box .bool b) l ρ σ := ⟨τ, b, rfl, rfl⟩
  obtain ⟨u, hu, he⟩ := hit.choose_spec
  have eq : hit.choose = τ := by cases inj hu; exact he.symm
  change (if h : ∃ σ, row.tree.Matches ops (ops.make key box .bool b) l ρ σ
    then some h.choose else none) = some τ
  rw [dite_eq_left hit, eq]
  rfl

private abbrev X : Datatypes.Instance types 0 :=
  ⟨⟨types[0]'(by decide), .head _⟩, Fin.elim0, fun _ => .bool⟩
private abbrev tag : X.Tag := ⟨0, by decide +kernel⟩

private theorem injective (I : Inputs D) (M : Valuation D store) (h : group.Means I M) (δ : TyEnv 0) :
    Function.Injective ((I.ops δ).patterns.make key box .bool) := by
  intro u v eq
  let arg (b : Bool) : group.Payload δ X D := ⟨tag, Fin.cases b (fun i => i.elim0)⟩
  have equal : arg u = arg v := (h.variants δ X (by decide +kernel)).1 eq
  exact congrFun (eq_of_heq (Sigma.mk.inj equal).2) ⟨0, by decide +kernel⟩

private theorem sameRef (s : Scheme) (hs : store.known key s) (τ : Fin s.arity → Ty 0) :
    (⟨s, ⟨key, hs⟩, τ⟩ : Ref store.frag 0) = ref := by
  cases Option.some.inj (known.symm.trans hs)
  have : τ = ref.args := funext fun i => i.elim0
  cases this
  rfl

private theorem equation (I : Inputs D) (M : Valuation D store) (h : group.Means I M) (δ : TyEnv 0) :
    ref.eval M.plain δ = (I.ops δ).patterns.make key box .bool := by
  obtain ⟨lookup, eq⟩ := h.equation δ X tag
  have same := sameRef _ lookup X.types
  have val {r : Ref store.frag 0} (he : r = ref) : HEq (ref.eval M.plain δ) (r.eval M.plain δ) := by
    cases he; rfl
  exact eq_of_heq ((val same).trans eq)

/-- Use just the published equation and no-confusion law of the parsed
datatype. This scoped reading of answer returns false in every such model. -/
private theorem reads_payload (I : Inputs D) (M : Valuation D store) (h : group.Means I M) (δ : TyEnv 0) :
    Demand.denote destructure I M δ (fun i => i.elim0) = false := by
  let ρ : Env δ l.ctx := Env.push (fun i => i.elim0) true
  have p : arms.Priority (I.ops δ).patterns ρ (ref.eval M.plain δ false) 0 (ρ.push (a := .bool) false) := by
    rw [equation I M h δ]
    exact priority _ (injective I M h δ) ρ false
  let branch : ∀ i, (arms.sites .bool i).Value (ps := []) δ :=
    fun i => (child i.succ).denote (ps := []) M.plain δ (I.handler (ps := []) M δ)
  change arms.select (r := .bool) (I.ops δ).patterns branch ρ (ref.eval M.plain δ false) _ = false
  rw [Patterns.Arms.select_eq p]
  rfl

/- A bare Box can bind. A nearer global with the same spelling can
hide the constructor. A local cannot turn its application into a function. -/
example : Variable store ns [] "Box" := .inr (.inr ⟨key, box, .bool, [], registered⟩)

private abbrev nearer := ns.overlay (.mk [] [("Box", ["Other", "f"])] [])
private abbrev locals : Pattern.Locals 0 := ("Box", .arr .bool .bool) :: l

/-- With an ordinary name visible, the function body can call an older
local Box and the continuation still sees the outer x. -/
example : Judges store nearer [] (demand.forms store nearer) ["Box", "x"]
    (scope locals).val (.letIn binding body) .bool :=
  .letIn (x := name) (a := .arr .bool .bool) rfl rfl
    (.lam (x := "x") (.inl (by simp)) (by decide) ⟨argName, none, rfl, rfl, by simp⟩
      (.app (.var (i := 1) rfl rfl) .bool))
    (.var (i := 2) rfl rfl)

private theorem shadowed (Γ : Ctx 0 1) (a) :
    ¬ Judges store ns [] (demand.forms store ns) ["Box"] Γ (.letIn binding body) a :=
  fun h => (h.applied_constructor (arg := arg) rfl (k := key) rfl).1 (.head _)

private theorem overapplied (p : Surface.Pattern) (a) :
    ¬ Judges store ns [] (demand.forms store ns) ["x"] (scope l).val
      (.letIn {binding with head := .function name [arg, p]} body) a := by
  intro h
  obtain ⟨_, _, ts, c, _⟩ := h.applied_constructor (arg := arg) rfl (k := key) rfl
  obtain ⟨_, args, _⟩ := c.specialization known
  have := congrArg List.length args
  simp at this

private theorem only_x {ps : List String} {a : Ty ps.length} {t : Patterns.Tree a}
    (h : Patterns.Reads ns store.values ps [] ["x"] arg t) : t = .bind "x" := by
  cases h with
  | bind => rfl
  | constant free _ => exact (free rfl (.head _)).elim

/-- Every reading of the row binds exactly one Boolean x. -/
private theorem exact_binder {a bound}
    (r : Patterns.Binds ns [] [] (Patterns.localBinding ns binding).1 a bound ["x"] store.values) :
    bound = l := by
  obtain ⟨_, ts, pats, sig, read, eq⟩ := r.reads.applied_constructor (arg := arg) rfl (k := key) rfl
  obtain ⟨_, types, _⟩ := sig.specialization known
  have ty : ts 0 = .bool := (List.cons.inj types).1
  have sc := (r.scope []).trans (List.append_nil _)
  rw [eq] at sc
  change (pats 0).scope [] = bound at sc
  rw [only_x (read 0)] at sc
  change [("x", ts 0)] = bound at sc
  rw [ty] at sc
  exact sc.symm

end Silmaril.Logic.Lem.Reconstruction.Language.ScopeTests.Box
