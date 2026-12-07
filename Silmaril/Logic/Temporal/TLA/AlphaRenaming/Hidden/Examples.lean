module

public import Silmaril.Logic.Temporal.TLA.AlphaRenaming.Hidden.Thms
public import Silmaril.Logic.Temporal.TLA.Thms
meta import Silmaril.Logic.Temporal.TLA.AlphaRenaming.Hidden.Defs
meta import Silmaril.Logic.Temporal.TLA.DataElab.Temporal.Defs
meta import Silmaril.Logic.Temporal.TLA.Surface.Parser.Defs
public import Lean
public meta import Lean

/-! # A hidden binder through INSTANCE: compiled reading and kernel claims

The home module, and a host whose replacement for `x` is spelled like the binder:

```
---- MODULE HiddenHome ----
VARIABLE x
NoDelay == \AA h : (h = FALSE /\ [][h = TRUE /\ h' = FALSE]_x) => [](x = TRUE)
====

---- MODULE HiddenHostVar ----
VARIABLE h
I == INSTANCE HiddenHome WITH x <- h
Bound == I!NoDelay
====
```

A hidden `h` that starts FALSE licenses a change of `x` only on a step where `h`
falls from TRUE to FALSE. Because the witnesses range over stutter-equivalent
extensions (book §16.2.4), one can always insert that fall, so `NoDelay` holds
exactly when `x` is always TRUE. `HiddenHostConst` declares `CONSTANT h`
instead, and `HiddenHome` is also read with the binder spelled `k`.

* **Compiled** (at elaboration time): `Surface.Parser.parseModule`,
  `Resolution.resolveWith .instanceSyntax` and `DataElab.Temporal.lowerFormula`
  with `universalReplay` run on the source texts. `by_elab` quotes the parsed
  home modules and the lowered formulas.
* **Kernel**: each quoted parse is `Spec.toSurface` of a fragment term, and each
  quoted lowering is `Fml.lower` of the home body with the WITH environment and
  declaration-site coordinates, by `rfl`. Then:
  * `renamed_eq`: the renamed home's compiled replay equals the original's, by
    `Fml.lower_renameBinder`, not by evaluation;
  * `bound_toFormula`: the compiled replay is the reference formula, by
    `Fml.lower_toFormulaIn` and `Fml.admissible_declared`;
  * `bound_iff`, `const_iff`, `home_iff`: under every interpretation with any
    value type, the variable replay holds iff the host `h` is always TRUE, the
    constant replay iff the constant `h` is TRUE, the home formula iff `x` is
    always TRUE;
  * `bound_iff_home`, `const_iff_home`: each replay is the home formula on the
    image of the substitution's state map, by `Fml.lower_instance`;
  * `bound_reindex`: any admissible hidden coordinate gives the same formula.
* **Controls**: putting the binder on the host `h` coordinate is not
  admissible; that lowering is the lowering of the aliased home text
  `\AA x : …`, which fails on every behavior, while `Bound` holds when `h` is
  always TRUE. The compiled resolver rejects the aliased home and the captured
  host text, and the compiled replay is rejected without the opt-in.

The kernel does not see the parser, the resolver or the lowering: it checks the
quoted outputs on these fixtures. -/

namespace Silmaril.Logic.Temporal.TLA.AlphaRenaming.Hidden.Examples

open Resolution DataElab DataElab.Temporal
open Surface (Ident)

/-! ## Fragment terms -/

/-- The body of `NoDelay`, with the binder spelled `binder`. -/
def noDelayBody (binder : Ident) : Fml :=
  .implies
    (.conj (.state (.data (.eq (.name binder) (.bool false))))
      (.boxAction (.conj (.data (.eq (.name binder) (.bool true)))
        (.data (.eq (.prime (.name binder)) (.bool false)))) (.name "x")))
    (.always (.state (.data (.eq (.name "x") (.bool true)))))

/-- `NoDelay` with the binder spelled `binder`. -/
def noDelayWith (binder : Ident) : Fml := .hidden .forall binder (noDelayBody binder)

def noDelay : Fml := noDelayWith "h"

def homeSpec (body : Fml) : Spec := ⟨"HiddenHome", ["x"], "NoDelay", body⟩

/-- The source rename `h ↦ k`, and the alias `h ↦ x` onto the home variable. -/
example : noDelay.renameBinder "k" = some (noDelayWith "k") := rfl
example : noDelay.renameBinder "x" = some (noDelayWith "x") := rfl

theorem k_fresh : "k" ∉ (noDelayBody "h").names := by decide
theorem x_not_fresh : "x" ∈ (noDelayBody "h").names := by decide

def homeSite : Site := Spec.site "HiddenHome"
def xId : BindingId := .declared ⟨"HiddenHome", [.unit 0, .member 0]⟩
def hostVar : BindingId := .declared ⟨"HiddenHostVar", [.unit 0, .member 0]⟩
def hostConst : BindingId := .declared ⟨"HiddenHostConst", [.unit 0, .member 0]⟩

/-- `x` lowers to `ref`; no other spelling is free in `NoDelay`. -/
def envWith (ref : Ref) : Env := fun spelling => if spelling = "x" then ref else .rigid (.builtin (.ident spelling))

def envVar : Env := envWith (.flexible hostVar)
def envConst : Env := envWith (.rigid hostConst)
def envHome : Env := envWith (.flexible xId)

def noPrimitives : ExternalSignature := fun _ => none

/-! ## Compiled reading -/

meta section

open Lean Elab Term

deriving instance ToExpr for Resolution.Fixity
deriving instance ToExpr for Resolution.Name
deriving instance ToExpr for Resolution.Step
deriving instance ToExpr for Resolution.Site
deriving instance ToExpr for Resolution.BindingId
deriving instance ToExpr for DataElab.Logic
deriving instance ToExpr for Surface.Quantifier

private def signature : ExternalSignature := fun _ => none

private def homeText (binder : String) : String :=
  s!"---- MODULE HiddenHome ----\nVARIABLE x\nNoDelay == \\AA {binder} : ({binder} = FALSE /\\ " ++
    s!"[][{binder} = TRUE /\\ {binder}' = FALSE]_x) => [](x = TRUE)\n====\n"

private def hostText (name declaration : String) : String :=
  s!"---- MODULE {name} ----\n{declaration} h\nI == INSTANCE HiddenHome WITH x <- h\nBound == I!NoDelay\n====\n"

private def capturedText : String :=
  "---- MODULE HiddenHostCaptured ----\nVARIABLE h\n" ++
    "Captured == \\AA h : (h = FALSE /\\ [][h = TRUE /\\ h' = FALSE]_h) => [](h = TRUE)\n====\n"

private def parse (text : String) : IO Surface.Module :=
  IO.ofExcept ((Surface.Parser.parseModule text).mapError reprStr)

private def pair (host : ModuleId) (hostSource : String) (binder : String) :
    IO (Except Resolution.Diagnostic CheckedRegistry) := do
  return resolveWith .instanceSyntax
    [(host, .parsed (← parse hostSource) [("HiddenHome", "HiddenHome")]),
     ("HiddenHome", .parsed (← parse (homeText binder)) [])] host

private def single (name : ModuleId) (text : String) : IO (Except Resolution.Diagnostic CheckedRegistry) := do
  return resolveWith .levelSyntax [(name, .parsed (← parse text) [])] name

private def lowered (registry : IO (Except Resolution.Diagnostic CheckedRegistry)) (name : String)
    (universalReplay := true) : IO (Except String (Form signature)) := do
  let .ok registry ← registry | throw (IO.userError "the fixture did not resolve")
  let some binding := (registry.moduleAt registry.root).bind (·.bindingAt (.ident name))
    | throw (IO.userError s!"missing definition {name}")
  return (lowerFormula registry [] signature 64 binding.id (universalReplay := universalReplay)).map
    (·.form) |>.mapError reprStr

private def node (ctor : Lean.Name) (fields : Array Lean.Expr) : Lean.Expr :=
  mkAppN (Lean.mkConst ctor) (#[Lean.mkConst ``noPrimitives, Lean.mkConst ``Fragment.core] ++ fields)

private partial def quoteData : Term signature → TermElabM Lean.Expr
  | .flexible id => return node ``Term.flexible #[toExpr id]
  | .rigid id => return node ``Term.rigid #[toExpr id]
  | .boolean value => return node ``Term.boolean #[toExpr value]
  | .prime site operand => return node ``Term.prime #[toExpr site, ← quoteData operand]
  | .eq negated l r => return node ``Term.eq #[toExpr negated, ← quoteData l, ← quoteData r]
  | term => throwError "unexpected fixture data term: {reprStr term}"

private def quoteScoped (e : ScopedExpr signature) : TermElabM Lean.Expr := do
  Meta.mkAppM ``ScopedExpr.mk #[← quoteData e.term, toExpr e.slots, ← Meta.mkEqRefl (toExpr true)]

private partial def quotePred : Predicate signature → TermElabM Lean.Expr
  | .data e => do Meta.mkAppM ``Predicate.data #[← quoteScoped e]
  | .binary op p q => do Meta.mkAppM ``Predicate.binary #[toExpr op, ← quotePred p, ← quotePred q]
  | _ => throwError "unexpected fixture predicate"

private partial def quoteForm : Form signature → TermElabM Lean.Expr
  | .state p => do Meta.mkAppM ``Form.state #[← quotePred p]
  | .binary op p q => do Meta.mkAppM ``Form.binary #[toExpr op, ← quoteForm p, ← quoteForm q]
  | .flexQuant kind id p => do Meta.mkAppM ``Form.flexQuant #[toExpr kind, toExpr id, ← quoteForm p]
  | .always p => do Meta.mkAppM ``Form.always #[← quoteForm p]
  | .alwaysBracket p obs => do
    let scopedType := mkApp2 (Lean.mkConst ``ScopedExpr) (Lean.mkConst ``noPrimitives) (Lean.mkConst ``Fragment.core)
    Meta.mkAppM ``Form.alwaysBracket #[← quotePred p, ← Meta.mkListLit scopedType (← obs.mapM quoteScoped)]
  | _ => throwError "unexpected fixture temporal form"

private def emitForm (registry : IO (Except Resolution.Diagnostic CheckedRegistry)) (name : String) :
    TermElabM Lean.Expr := do
  match ← lowered registry name with
  | .ok form => quoteForm form
  | .error problem => throwError "{name}: {problem}"

private def surface (name : Lean.Name) (args : Array Lean.Expr) : Lean.Expr :=
  mkAppN (Lean.mkConst (`Silmaril.Logic.Temporal.TLA.Surface ++ name)) args

private def emptyList (type : Lean.Name) : Lean.Expr :=
  mkApp (Lean.mkConst ``List.nil [0]) (Lean.mkConst (`Silmaril.Logic.Temporal.TLA.Surface ++ type))

/-- Quote a parsed expression of the fragment. Any other form is an error. -/
private partial def quoteSurface : Surface.Expr → TermElabM Lean.Expr
  | .ref (.operator (.ident spelling)) [] [] =>
    return surface `Expr.ref #[surface `RefHead.operator #[surface `OperatorName.ident #[toExpr spelling]],
      emptyList `OpArg, emptyList `Selector]
  | .postfix .prime operand =>
    return surface `Expr.postfix #[surface `PostfixOp.prime #[], ← quoteSurface operand]
  | .prefix .always operand =>
    return surface `Expr.prefix #[surface `PrefixOp.always #[], ← quoteSurface operand]
  | .infix (.symbol spelling) left right =>
    return surface `Expr.infix #[surface `InfixOp.symbol #[toExpr spelling], ← quoteSurface left,
      ← quoteSurface right]
  | .action .square body subscript =>
    return surface `Expr.action #[surface `ActionBracket.square #[], ← quoteSurface body,
      ← quoteSurface subscript]
  | .temporalQuant kind [binder] body =>
    return surface `Expr.temporalQuant #[toExpr kind, toExpr [binder], ← quoteSurface body]
  | expr => throwError "parsed expression outside the fragment: {reprStr expr}"

private def emitParsed (binder : String) : TermElabM Lean.Expr := do
  match ← parse (homeText binder) with
  | ⟨name, [], [.variables variables, .definition (.operator .ordinary (.ident definition []) body)]⟩ =>
    let units := [surface `ModuleUnit.variables #[toExpr variables],
      surface `ModuleUnit.definition #[surface `Definition.operator #[surface `Visibility.ordinary #[],
        surface `OperatorHead.ident #[toExpr definition, emptyList `OperatorDecl], ← quoteSurface body]]]
    return surface `Module.mk #[toExpr name, toExpr ([] : List String),
      ← Meta.mkListLit (Lean.mkConst ``Surface.ModuleUnit) units]
  | module => throwError "parsed module outside the fragment: {reprStr module}"

private def hostVarPair (binder : String) := pair "HiddenHostVar" (hostText "HiddenHostVar" "VARIABLE") binder
private def hostConstPair := pair "HiddenHostConst" (hostText "HiddenHostConst" "CONSTANT") "h"

end

/-! ## Compiled controls -/

open Lean in
run_cmd do
  -- Without the opt-in, level replay stops at the home `\AA`.
  for registry in [hostVarPair "h", hostConstPair] do
    let .error problem ← lowered registry "Bound" (universalReplay := false)
      | throwError "the replay lowered without the universal opt-in"
    unless (problem.splitOn "instanceImplicitBinding").length > 1 do
      throwError "unexpected rejection {problem}"
  -- The alias `\AA x` reuses the home variable's name: rejected at the binder.
  let .error ⟨site, .conflictingName (.ident "x") previous⟩ ← single "HiddenHome" (homeText "x")
    | throwError "the aliased home resolved"
  unless site = ⟨"HiddenHome", [.unit 1, .body, .binder 0]⟩ && previous = xId do
    throwError "unexpected alias diagnostic at {reprStr site}"
  -- The captured host text binds the host's own `h`: rejected at the binder.
  let .error ⟨site, .conflictingName (.ident "h") previous⟩ ← single "HiddenHostCaptured" capturedText
    | throwError "the captured host text resolved"
  unless site = ⟨"HiddenHostCaptured", [.unit 1, .body, .binder 0]⟩ &&
      previous = .declared ⟨"HiddenHostCaptured", [.unit 0, .member 0]⟩ do
    throwError "unexpected capture diagnostic at {reprStr site}"

/-! ## The parsed homes are the fragment terms -/

noncomputable def parsedHome : Surface.Module := by_elab emitParsed "h"
noncomputable def parsedRenamed : Surface.Module := by_elab emitParsed "k"
noncomputable def parsedAlias : Surface.Module := by_elab emitParsed "x"

theorem parsed_home : parsedHome = (homeSpec noDelay).toSurface := rfl
theorem parsed_renamed : parsedRenamed = (homeSpec (noDelayWith "k")).toSurface := rfl
theorem parsed_alias : parsedAlias = (homeSpec (noDelayWith "x")).toSurface := rfl

/-! ## The compiled lowerings are the model's -/

noncomputable def bound : Form noPrimitives := by_elab emitForm (hostVarPair "h") "Bound"
noncomputable def boundRenamed : Form noPrimitives := by_elab emitForm (hostVarPair "k") "Bound"
noncomputable def boundConst : Form noPrimitives := by_elab emitForm hostConstPair "Bound"
noncomputable def home : Form noPrimitives := by_elab emitForm (single "HiddenHome" (homeText "h")) "NoDelay"

theorem lowered_bound : bound = noDelay.lower envVar .declared homeSite := rfl
theorem lowered_renamed : boundRenamed = (noDelayWith "k").lower envVar .declared homeSite := rfl
theorem lowered_const : boundConst = noDelay.lower envConst .declared homeSite := rfl
theorem lowered_home : home = noDelay.lower envHome .declared homeSite := rfl

/-- The binder is the home declaration site, apart from the host `h` that `x` now reads. -/
example : ∃ body, bound = .flexQuant .forall (.declared ⟨"HiddenHome", [.unit 1, .body, .binder 0]⟩) body :=
  ⟨_, rfl⟩

/-- **Source spelling.** The renamed home replays to the same compiled form. This uses
`Fml.lower_renameBinder`, not an evaluation of the renamed replay. -/
theorem renamed_eq : boundRenamed = bound := by
  rw [lowered_renamed, lowered_bound,
    show noDelayWith "k" = .hidden .forall "k" ((noDelayBody "h").rename "h" "k") from rfl]
  exact Fml.lower_renameBinder .declared envVar homeSite .forall _ k_fresh

/-! ## Declaration identity and reference denotation -/

private theorem below (ref : Ref) (h : ∀ path, ref = .flexible (.declared ⟨"HiddenHome", path⟩) → path.length ≤ 2)
    (spelling : Ident) (path : Path)
    (e : envWith ref spelling = .flexible (.declared ⟨homeSite.moduleId, path⟩)) :
    path.length ≤ homeSite.path.length := by
  unfold envWith at e
  split at e
  · exact h path e
  · cases e

theorem admissible_var : noDelay.Admissible envVar .declared homeSite :=
  Fml.admissible_declared _ _ _ (below _ fun _ h => by simp [hostVar] at h)
theorem admissible_const : noDelay.Admissible envConst .declared homeSite :=
  Fml.admissible_declared _ _ _ (below _ fun _ h => by cases h)
theorem admissible_home : noDelay.Admissible envHome .declared homeSite :=
  Fml.admissible_declared _ _ _ (below _ fun _ h => by cases h; exact Nat.le_refl _)

universe u

variable {V : Type u} (I : Interpretation V noPrimitives) (ρ : RigidEnv V)

/-- The compiled replay is the reference formula at the host valuation. -/
theorem bound_toFormula : bound.toFormula I ρ = noDelay.denote I.booleans (envVar.valuation ρ id) :=
  lowered_bound ▸ noDelay.lower_toFormulaIn I ρ _ .declared envVar homeSite admissible_var id

/-! ## Meaning under every interpretation -/

section Reference

variable (B : Booleans V)

private theorem distinct : B.trueValue ≠ B.falseValue := fun h => B.not_holds_false (h ▸ B.holds_true)

private theorem holds_ofProp (p : Prop) : B.holds (B.ofProp p) ↔ p := by
  classical
  by_cases hp : p <;> simp [Booleans.ofProp, hp, B.holds_true, B.not_holds_false]

private theorem holds_and (p q : Prop) : B.holds (Logic.and.eval B (B.ofProp p) (B.ofProp q)) ↔ p ∧ q := by
  classical
  by_cases hp : p <;> by_cases hq : q <;>
    simp [Logic.eval, Logic.holds, Booleans.ofProp, Booleans.IsBoolean, hp, hq, B.holds_true,
      B.not_holds_false, distinct B]

/-- The body of `NoDelay` with `x` read by `r` on the visible state and the binder on the
hidden coordinate. -/
def body {T : Type u} (r : T → V) (τ : Behavior (T × V)) : Prop :=
  ((τ 0).2 = B.falseValue ∧ ∀ n, ((τ n).2 = B.trueValue ∧ (τ (n + 1)).2 = B.falseValue) ∨
      r (τ (n + 1)).1 = r (τ n).1) →
    ∀ n, r (τ n).1 = B.trueValue

private theorem assign_x {T : Type u} (val : T → Ident → V) (z : T × V) :
    assign (val z.1) "h" z.2 "x" = val z.1 "x" := rfl

theorem noDelay_sat {T : Type u} (val : T → Ident → V) (σ : Behavior T) :
    (noDelay.denote B val).Sat σ ↔
      ∀ τ : Behavior (T × V), StutterEquiv σ (τ.map Prod.fst) → body B (fun s => val s "x") τ := by
  show (Formula.forallFlex _).Sat σ ↔ _
  rw [Formula.sat_forallFlex]
  refine forall_congr' fun τ => imp_congr_right fun _ => ?_
  simp only [body, noDelayBody, Formula.Sat, Formula.imp, Formula.Holds, Fml.denote, Act.eval, Expr.eval, assign_x,
    holds_ofProp, holds_and, Action.bracket, Action.unchanged, Action.prime, Action.current]
  simp [assign]

/-- Doubling every state gives room for a hidden fall before each visible change. -/
private def doubled : Retiming where
  index i := i / 2
  zero := rfl
  step i := by omega
  cofinal j := ⟨2 * j, by omega⟩

/-- Over stutter-equivalent extensions the body holds everywhere exactly when the
visible variable is always TRUE: some extension inserts each fall it needs. -/
theorem body_all_iff {T : Type u} (r : T → V) (σ : Behavior T) :
    (∀ τ : Behavior (T × V), StutterEquiv σ (τ.map Prod.fst) → body B r τ) ↔ ∀ n, r (σ n) = B.trueValue := by
  classical
  constructor
  · intro all n
    let hidden : Nat → V := fun i =>
      if i % 2 = 1 ∧ r (σ (i / 2 + 1)) ≠ r (σ (i / 2)) then B.trueValue else B.falseValue
    let τ : Behavior (T × V) := fun i => (σ (i / 2), hidden i)
    have projection : τ.map Prod.fst = σ.retime doubled := rfl
    have hyp := all τ (projection ▸ StutterEquiv.retime σ doubled) ⟨by simp [τ, hidden], fun i => ?_⟩ (2 * n)
    · simpa [τ] using hyp
    · rcases Nat.mod_two_eq_zero_or_one i with even | odd
      · right
        simp only [τ]
        rw [show (i + 1) / 2 = i / 2 by omega]
      · have next : (i + 1) / 2 = i / 2 + 1 := by omega
        have parity : (i + 1) % 2 = 0 := by omega
        by_cases moved : r (σ (i / 2 + 1)) = r (σ (i / 2))
        · right
          simp only [τ]
          rw [next, moved]
        · left
          simp [τ, hidden, next, parity, odd, moved]
  · intro all τ equivalent _ n
    let always : Formula T := .always (.state fun s => r s = B.trueValue)
    exact (always.sat_stutterInvariant equivalent).1 (fun j _ => all j) n (Nat.zero_le n)

theorem noDelay_iff {T : Type u} (val : T → Ident → V) (σ : Behavior T) :
    (noDelay.denote B val).Sat σ ↔ ∀ n, val (σ n) "x" = B.trueValue := by
  rw [noDelay_sat]
  exact body_all_iff B (fun s => val s "x") σ

/-- The aliased reading `\AA x : …`: the binder captures every `x`, and a hidden `x`
that stays FALSE meets the hypothesis and breaks the conclusion. -/
theorem alias_never {T : Type u} (val : T → Ident → V) (σ : Behavior T) :
    ¬ ((noDelayWith "x").denote B val).Sat σ := by
  intro holds
  have := (Formula.sat_forallFlex _ σ).1 holds (fun n => (σ n, B.falseValue)) (StutterEquiv.refl σ)
  simp [noDelayBody, Formula.Sat, Formula.imp, Formula.Holds, Fml.denote, Act.eval, Expr.eval, assign,
    holds_ofProp, holds_and, Action.bracket, Action.unchanged, Action.prime, Action.current] at this
  exact distinct B this.symm

end Reference

/-- **Variable replacement.** The replay holds iff the host `h` is always TRUE. -/
theorem bound_iff (σ : Behavior (State V)) :
    (bound.toFormula I ρ).Sat σ ↔ ∀ n, σ n hostVar = I.booleans.trueValue := by
  rw [bound_toFormula]
  exact noDelay_iff I.booleans _ σ

/-- **Constant replacement.** The replay holds iff the constant `h` is TRUE. -/
theorem const_iff (σ : Behavior (State V)) :
    (boundConst.toFormula I ρ).Sat σ ↔ ρ hostConst = I.booleans.trueValue := by
  rw [lowered_const, Form.toFormula, Form.toFormulaWith,
    noDelay.lower_toFormulaIn I ρ _ .declared envConst homeSite admissible_const id, noDelay_iff]
  exact ⟨fun h => h 0, fun h _ => h⟩

/-- The home formula alone holds iff `x` is always TRUE. -/
theorem home_iff (σ : Behavior (State V)) :
    (home.toFormula I ρ).Sat σ ↔ ∀ n, σ n xId = I.booleans.trueValue := by
  rw [lowered_home, Form.toFormula, Form.toFormulaWith,
    noDelay.lower_toFormulaIn I ρ _ .declared envHome homeSite admissible_home id, noDelay_iff]
  rfl

/-- The renamed home replays to the same meaning. -/
theorem renamed_iff (σ : Behavior (State V)) :
    (boundRenamed.toFormula I ρ).Sat σ ↔ ∀ n, σ n hostVar = I.booleans.trueValue := by
  rw [renamed_eq]
  exact bound_iff I ρ σ

/-! ## Instantiation as a state map -/

/-- The state map of `WITH x <- h` for a host variable `h`. -/
def homeOfVar (s : State V) : State V := fun id => if id = xId then s hostVar else s id

/-- The state map of `WITH x <- h` for a host constant `h`. -/
def homeOfConst (s : State V) : State V := fun id => if id = xId then ρ hostConst else s id

private theorem agree (ref : Ref) (g : State V → State V) (h : ∀ s, ref.read ρ s = g s xId)
    (spelling : Ident) (s : State V) : (envWith ref spelling).read ρ s = (envHome spelling).read ρ (g s) := by
  unfold envHome envWith
  split
  · exact h s
  · rfl

theorem bound_iff_home (σ : Behavior (State V)) :
    (bound.toFormula I ρ).Sat σ ↔ (home.toFormula I ρ).Sat (σ.map homeOfVar) := by
  rw [lowered_bound, lowered_home]
  exact Fml.lower_instance I ρ _ _ _ _ _ homeOfVar admissible_var admissible_home
    (agree ρ _ _ fun _ => by simp [homeOfVar, Ref.read]) σ

theorem const_iff_home (σ : Behavior (State V)) :
    (boundConst.toFormula I ρ).Sat σ ↔ (home.toFormula I ρ).Sat (σ.map (homeOfConst ρ)) := by
  rw [lowered_const, lowered_home]
  exact Fml.lower_instance I ρ _ _ _ _ _ (homeOfConst ρ) admissible_const admissible_home
    (agree ρ _ _ fun _ => by simp [homeOfConst, Ref.read]) σ

/-! ## Private coordinates: reindexing and capture -/

/-- **Reindexing.** Every admissible hidden coordinate gives the compiled replay's formula. -/
theorem bound_reindex (coord : Site → BindingId) (adm : noDelay.Admissible envVar coord homeSite) :
    (noDelay.lower envVar coord homeSite).toFormula I ρ = bound.toFormula I ρ := by
  rw [lowered_bound]
  exact noDelay.lower_reindex I ρ _ envVar homeSite adm admissible_var id

/-- A coordinate of a module that nothing declares is admissible. -/
example : noDelay.Admissible envVar (fun _ => .declared ⟨"Private", []⟩) homeSite := by
  refine ⟨fun spelling _ => ?_, ⟨trivial, trivial⟩, trivial⟩
  unfold envVar envWith
  split <;> simp [hostVar]

/-- Putting the binder on the coordinate that the replacement reads. -/
def captured : Site → BindingId := fun _ => hostVar

theorem captured_not_admissible : ¬ noDelay.Admissible envVar captured homeSite :=
  fun adm => adm.1 "x" (by decide) rfl

/-- The captured lowering is, by `rfl`, the admissible lowering of the aliased home
text `\AA x : …`: capture at the target is alias at the source. -/
theorem captured_eq_alias :
    noDelay.lower (signature := noPrimitives) envVar captured homeSite =
      (noDelayWith "x").lower envVar captured homeSite := rfl

theorem alias_admissible : (noDelayWith "x").Admissible envVar captured homeSite := by
  refine ⟨fun spelling ne => ?_, ⟨trivial, trivial⟩, trivial⟩
  simp [envVar, envWith, ne]

theorem captured_never (σ : Behavior (State V)) :
    ¬ ((noDelay.lower envVar captured homeSite).toFormula I ρ).Sat σ := by
  rw [captured_eq_alias, Form.toFormula, Form.toFormulaWith,
    Fml.lower_toFormulaIn I ρ _ captured _ envVar homeSite alias_admissible id]
  exact alias_never I.booleans _ σ

/-- Every variable is TRUE at every instant. -/
def top : Behavior (State V) := fun _ _ => I.booleans.trueValue

/-- **Capture control.** On `top` the replay holds and the captured lowering fails. -/
theorem bound_and_not_captured :
    (bound.toFormula I ρ).Sat (top I) ∧ ¬ ((noDelay.lower envVar captured homeSite).toFormula I ρ).Sat (top I) :=
  ⟨(bound_iff I ρ _).2 fun _ => rfl, captured_never I ρ _⟩

/-- **Alias control.** The aliased home text is not a fresh rename, so
`Fml.lower_renameBinder` does not apply to it. -/
example : ¬ "x" ∉ (noDelayBody "h").names := fun h => h x_not_fresh

open Lean in
run_cmd do
  let declarations := [``Fml.lower_toFormulaIn, ``Fml.lower_reindex, ``Fml.lower_renameBinder,
    ``Fml.admissible_declared, ``Fml.denote_map, ``Fml.lower_instance, ``parsed_home, ``parsed_renamed,
    ``parsed_alias, ``lowered_bound, ``lowered_renamed, ``lowered_const, ``lowered_home, ``renamed_eq,
    ``bound_toFormula, ``noDelay_iff, ``alias_never, ``bound_iff, ``const_iff, ``home_iff, ``renamed_iff,
    ``bound_iff_home, ``const_iff_home, ``bound_reindex, ``captured_not_admissible, ``captured_eq_alias,
    ``captured_never, ``bound_and_not_captured]
  for name in declarations do
    let axioms ← collectAxioms name
    unless axioms.all (· ∈ [``propext, ``Classical.choice, ``Quot.sound]) do
      throwError "unexpected axioms for {name}: {axioms}"
  -- The derived claims go through the general theorems, not through evaluation.
  let env ← getEnv
  for (root, required) in [(``renamed_eq, ``Fml.lower_renameBinder),
      (``bound_toFormula, ``Fml.lower_toFormulaIn), (``bound_iff_home, ``Fml.lower_instance),
      (``bound_reindex, ``Fml.lower_reindex), (``admissible_var, ``Fml.admissible_declared)] do
    let some info := env.find? root | throwError "missing {root}"
    unless info.getUsedConstantsAsSet.contains required do
      throwError "{root} does not use {required}"
  logInfo m!"Transitive axiom audit passed for {declarations.length} hidden-binder declarations"

end Silmaril.Logic.Temporal.TLA.AlphaRenaming.Hidden.Examples
