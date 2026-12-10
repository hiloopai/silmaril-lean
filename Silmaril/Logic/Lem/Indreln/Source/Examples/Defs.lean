module

public import Silmaril.Logic.Lem.Indreln.Source.Check
public import Silmaril.Logic.Lem.Surface.Defs

/-! # Testing the generated witness interface of Ott's reduce example

The test client supplies interpretations of the four earlier symbols
used in the rules from tests/backends/textests/out10.lem.
-/

@[expose] public section

namespace Silmaril.Logic.Lem.Indreln.Source.Examples

open Core Generation
open Elaboration (World Scope Key Check reject)

inductive Expr where
  | var (x : String)
  | lam (x : String) (t : Expr)
  | app (l r : Expr)
  deriving Repr, DecidableEq

def isVal : Expr → Bool
  | .lam .. => true
  | _ => false

/-- The fixture stops under a binder of the same name and never freshens names. -/
def subst (u : Expr) (x : String) : Expr → Expr
  | .var y => if x = y then u else .var y
  | .lam y t => .lam y (if x = y then t else subst u x t)
  | .app l r => .app (subst u x l) (subst u x r)

abbrev termCtor : TypeCtor := ⟨["Out10"], "term", 0, 0⟩
abbrev stringCtor : TypeCtor := ⟨[], "string", 0, 0⟩

abbrev term {n : Nat} : Ty n := .named termCtor Fin.elim0 Fin.elim0
abbrev str {n : Nat} : Ty n := .named stringCtor Fin.elim0 Fin.elim0

/-- This fixture has a single monomorphic header. Check its complete
syntax against the externally supplied nominal identity. -/
inductive HeaderType (ps : List String) : Surface.TypeNode → Ty ps.length → Prop where
  | mk {a b c rest} : Token a.val "term" → Token b.val "term" → Token c.val "bool" →
      HeaderType ps (.arrow a ⟨rest, .arrow b c⟩) (.arr term (.arr term .bool))

def headerType : Types where
  forms := HeaderType
  lower ps _ t :=
    match t with
    | ⟨span, .arrow a ⟨_, .arrow b c⟩⟩ => do
      let ⟨x, hx⟩ ← token a
      let ⟨y, hy⟩ ← token b
      let ⟨z, hz⟩ ← token c
      if h : x = "term" ∧ y = "term" ∧ z = "bool" then
        return ⟨_, HeaderType.mk (ps := ps) (h.1 ▸ hx) (h.2.1 ▸ hy) (h.2.2 ▸ hz)⟩
      else reject span "unexpected reduction header"
    | t => reject t.span "expected term -> term -> bool"

inductive Sym : Scheme → Type where
  | lam : Sym ⟨0, .arr str (.arr term term)⟩
  | app : Sym ⟨0, .arr term (.arr term term)⟩
  | isVal : Sym ⟨0, .arr term .bool⟩
  | subst : Sym ⟨0, .arr term (.arr str (.arr term term))⟩

abbrev earlier : Fragment := ⟨Sym⟩

def symbols : List (String × Elaboration.Entry earlier) := [
  ("T_lam", ⟨_, .lam⟩), ("T_app", ⟨_, .app⟩),
  ("is_val_of_term", ⟨_, .isVal⟩), ("tsubst_term", ⟨_, .subst⟩)]

def scope : Scope :=
  (symbols.map Prod.fst).foldl Scope.bind {path := ["Out10"], visible := .mk [] [] []}

def world : World where
  frag := World.initial.frag.sum earlier
  data := World.initial.data.comp Hom.left
  lists := World.initial.lists.comp Hom.left
  lookup k := match k with
    | ["Out10", x] => (symbols.lookup x).map (Elaboration.Entry.map Hom.right)
    | _ => none
  model := fun [_] => World.initial.model.sum fun s _ δ => (s.body.denote δ).point

@[instance_reducible] def types : TypeModel :=
  (TypeModel.unit.bind stringCtor (fun _ _ => ⟨String, ""⟩)).bind termCtor (fun _ _ => ⟨Expr, .var ""⟩)

def operations : @Model types earlier
  | _, .lam, _ => Expr.lam
  | _, .app, _ => Expr.app
  | _, .isVal, _ => isVal
  | _, .subst, _ => subst

/-- All checks use this model at the concrete carriers. -/
def model : @Model types world.frag :=
  @Model.sum types _ _ (@World.model World.initial types) operations

local instance : TypeModel := types

def assignment {n : Nat} : TyEnv n := fun _ => ⟨Unit, ()⟩

def asExpr {n : Nat} {a : Ty n} (h : a = term) (v : Val assignment a) : Expr :=
  show Val assignment (term : Ty n) from h ▸ v

def localValue {n : Nat} (a : Ty n) : String ⊕ Expr → Except String (Val assignment a)
  | .inl s => if h : a = str then .ok (h.symm ▸ (show Val assignment (str : Ty n) from s))
      else .error "expected string"
  | .inr t => if h : a = term then .ok (h.symm ▸ (show Val assignment (term : Ty n) from t))
      else .error "expected term"

variable {E : Environment} {rs : List Surface.Relation} {rules : List Surface.Rule}
  (b : Linked E world scope rs rules) (i : Fin rs.length)

abbrev W := Witness types assignment b.block i

/-- Consume a generated constructor name and its ordered fields, rejecting
incorrect field counts and types before running the semantic checker. -/
def build (name : String) (values : List (String ⊕ Expr)) (children : List (W b i)) :
    Except String (W b i) := do
  let some ⟨k, _⟩ := b.constructor? name | throw "unknown witness constructor"
  let r := clause b.block k
  if h : r.head.rel = i ∧ r.locals.arity = values.length ∧
      (calls r.premise).length = children.length then
    let ρ ← gather fun j => localValue (r.locals.types j) (values.get (j.cast h.2.1))
    let sub ← gather fun j : Child r =>
      if e : i = (child r j).rel then
        .ok (e ▸ (children.get (j.cast h.2.2)) : W b (child r j).rel)
      else .error "wrong subrelation"
    return h.1 ▸ (Witness.node k ρ sub : W b r.head.rel)
  else throw "wrong witness shape"

@[instance_reducible] def eqTerms (h : ∀ i j, (b.sig i).types j = term) :
    EqualArgs types b.sig assignment :=
  fun i x y =>
    letI (j : Fin (b.sig i).arity) : DecidableEq (Val assignment ((b.sig i).types j)) :=
      (h i j).symm ▸ (inferInstance : DecidableEq Expr)
    decidable_of_iff (∀ j, x j = y j) funext_iff.symm

/-- Check the requested names and mode, valid witnesses using each rule,
an invalid value guard and a valid child used at the wrong tuple. -/
def testReduce (resolver : Types) (d : Surface.Decl) : Except String Bool := do
  let a ← (linkDecl {types := resolver, typeNames := ["term", "var"]} world scope .hol d).mapError toString
  let b := a.linked
  let some ⟨⟨i, j⟩, _⟩ := b.function? "eval" | throw "no eval"
  let some ⟨k, _⟩ := b.checker? "reduce_check" | throw "no checker"
  let mode := b.mode i j
  if h : ∀ i j, (b.sig i).types j = term then
    let inspect := fun w => (b.check model (eqTerms b h) i w).map fun xs =>
      List.ofFn fun j => asExpr (h i j) (xs j)
    let id := Expr.lam "x" (.var "x")
    let v := Expr.lam "z" (.var "z")
    let red := Expr.app id v
    let base ← build b i "ax_app_witness" [.inl "x", .inr (.var "x"), .inr v] []
    let bad ← build b i "ax_app_witness" [.inl "x", .inr (.var "x"), .inr (.var "y")] []
    let l ← build b i "ctx_app_fun_witness" [.inr red, .inr id, .inr v] [base]
    let r ← build b i "ctx_app_arg_witness" [.inr id, .inr red, .inr v] [base]
    let mismatch ← build b i "ctx_app_arg_witness" [.inr id, .inr red, .inr id] [base]
    return k == i && (a.members.get i).witness.map (·.val) == some "reduce_witness" &&
      List.ofFn mode.input == [true, false] && mode.choice == .pure && !mode.witness &&
      !decide (mode.Covered b.block) && inspect base == some [red, v] &&
      inspect l == some [.app red id, .app v id] &&
      inspect r == some [.app id red, .app id v] &&
      (inspect bad).isNone && (inspect mismatch).isNone
  else throw "incorrect reduction types"

end Silmaril.Logic.Lem.Indreln.Source.Examples
