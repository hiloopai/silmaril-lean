module

public import Silmaril.Logic.Consequence.Resolution.Defs
public import Silmaril.Logic.Smt.Euf.Defs

/-! Clause replay with equality over declared constants of uninterpreted sorts.

Besides the propositional rules, the checked rules are unit disequality symmetry (`notSymm`),
binary unit transitivity (`trans`), reflexivity (`refl`), congruence under `not`, `and`, `or`
and `=` (`cong`), the equivalence tautologies `equiv_pos1` and `equiv_pos2`, the RARE rewrite
`eq-refl`, and evaluation of closed Boolean terms (`evaluate`). Equality between Boolean terms
means equivalence (`eval`). -/

@[expose] public section

namespace Silmaril.Consequence.Resolution.RigidEquality

open Silmaril.Logic.Smt

/-- Constant names and their uninterpreted sorts. -/
abbrev Declarations := List (String × String)

/-- The only uninterpreted operations are the declared constants. -/
inductive Symbol (decls : Declarations) :
    (n : Nat) → (Fin n → Uflia.SortCode String) → Uflia.SortCode String → Type where
  | rigid (name : String) {sort : String} (declared : decls.lookup name = some sort) :
      Symbol decls 0 Fin.elim0 (.user sort)

def signature (decls : Declarations) : Uflia.Signature String := ⟨Symbol decls⟩

abbrev Model (decls : Declarations) := Uflia.Model (signature decls)

/-- An SMT equality atom whose operands have the same declared sort. -/
def atom {decls : Declarations} {x y sort : String}
    (hx : decls.lookup x = some sort) (hy : decls.lookup y = some sort) : Euf.Atom (signature decls) :=
  ⟨.user sort, .app (Symbol.rigid x hx) (fun i => i.elim0),
    .app (Symbol.rigid y hy) (fun i => i.elim0)⟩

def eq (x y : String) : SE := .list [.atom "=", .atom x, .atom y]

/-- A declared constant denotes a value of an uninterpreted sort, not a truth value. -/
def isConstant (decls : Declarations) : SE → Bool
  | .atom x => (decls.lookup x).isSome
  | _ => false

/-- A Boolean operand: any term other than a declared constant. -/
def boolean (decls : Declarations) (t : SE) : Bool := !isConstant decls t

/-- `(= a b)` for arbitrary terms. `eq x y` is `equal (.atom x) (.atom y)`. -/
def equal (a b : SE) : SE := .list [.atom "=", a, b]

/-- Typed equality of two declared constants of one sort, via the existing typed SMT model. -/
noncomputable def termEq {decls : Declarations} (model : Model decls) : SE → SE → Prop
  | .atom x, .atom y =>
    ∃ (sort : String) (hx : decls.lookup x = some sort) (hy : decls.lookup y = some sort),
      model.Holds (atom hx hy).toSmt
  | _, _ => False

mutual

/-- **Truth of a term.** The propositional connectives are as in `Resolution.Holds`. An equality
with a declared constant operand is typed equality (`termEq`, false across sorts or with an
undeclared operand). An equality between two Boolean operands is equivalence. Every other term,
including an undeclared symbol, is false. -/
noncomputable def eval {decls : Declarations} (model : Model decls) : SE → Prop
  | .atom "true" => True
  | .atom "false" => False
  | .list [.atom "not", a] => ¬ eval model a
  | .list (.atom "or" :: as) => evalAny model as
  | .list (.atom "and" :: as) => evalAll model as
  | .list [.atom "=", a, b] =>
    if isConstant decls a || isConstant decls b then termEq model a b
    else (eval model a ↔ eval model b)
  | _ => False

noncomputable def evalAny {decls : Declarations} (model : Model decls) : List SE → Prop
  | [] => False
  | a :: as => eval model a ∨ evalAny model as

noncomputable def evalAll {decls : Declarations} (model : Model decls) : List SE → Prop
  | [] => True
  | a :: as => eval model a ∧ evalAll model as

end

/-- The valuation of non-connective terms used for clause truth. On the assertion fragment
(`isFormula`) an equality is exactly typed equality of the declared operands (`holds_eq`). -/
noncomputable def valuation {decls : Declarations} (model : Model decls) : SE → Prop :=
  eval model

/-- Satisfaction of an assertion, with the usual propositional connectives. -/
noncomputable def Holds {decls : Declarations} (model : Model decls) : SE → Prop :=
  Resolution.Holds (valuation model)

def compatible (decls : Declarations) (x y : String) : Bool :=
  match decls.lookup x with
  | some sort => decls.lookup y == some sort
  | none => false

mutual

/-- Recognize the assertion fragment before replay. -/
def isFormula (decls : Declarations) : SE → Bool
  | .atom "true" | .atom "false" => true
  | .list [.atom "=", .atom x, .atom y] => compatible decls x y
  | .list [.atom "not", a] => isFormula decls a
  | .list (.atom "and" :: as) | .list (.atom "or" :: as) => allFormulas decls as
  | _ => false

def allFormulas (decls : Declarations) : List SE → Bool
  | [] => true
  | a :: as => isFormula decls a && allFormulas decls as

end

inductive Rule where
  | propositional (rule : Resolution.Rule)
  | notSymm
  | trans
  | refl
  | cong
  | equivPos1
  | equivPos2
  /-- A named RARE rewrite instance with its term arguments. -/
  | rewrite (name : String) (args : List SE)
  | evaluate

/-- One unit disequality premise, with precisely its reversal as the conclusion. -/
def checkNotSymm (decls : Declarations) (premises : List Clause) (conclusion : Clause) : Bool :=
  match premises with
  | [[.list [.atom "not", .list [.atom "=", .atom x, .atom y]]]] =>
    compatible decls x y && decide (conclusion = [neg (eq y x)])
  | _ => false

/-- Two directed unit equalities `x = y` and `y = z` give exactly the unit `x = z`.
Either all three are constants declared in the same uninterpreted sort, or none of the three
terms is a declared constant (equivalence of Boolean terms). -/
def checkTrans (decls : Declarations) (premises : List Clause) (conclusion : Clause) : Bool :=
  match premises with
  | [[.list [.atom "=", .atom x, .atom y]], [.list [.atom "=", .atom y', .atom z]]] =>
    match decls.lookup y with
    | some sort =>
      decide (y' = y ∧ decls.lookup x = some sort ∧ decls.lookup z = some sort ∧
        conclusion = [eq x z])
    | none =>
      boolean decls (.atom x) && boolean decls (.atom z) &&
        decide (y' = y ∧ conclusion = [equal (.atom x) (.atom z)])
  | [[.list [.atom "=", x, y]], [.list [.atom "=", y', z]]] =>
    boolean decls x && boolean decls y && boolean decls z &&
      decide (y' = y ∧ conclusion = [equal x z])
  | _ => false

/-- No premises and the unit `(= t t)`. -/
def checkRefl (premises : List Clause) (conclusion : Clause) : Bool :=
  match premises, conclusion with
  | [], [.list [.atom "=", a, b]] => decide (a = b)
  | _, _ => false

/-- Premise `i` is exactly the unit `(= aᵢ bᵢ)`, one premise per argument, in order. -/
def congPremises : List Clause → List SE → List SE → Bool
  | [], [], [] => true
  | [.list [.atom "=", a', b']] :: ps, a :: as, b :: bs =>
    decide (a' = a ∧ b' = b) && congPremises ps as bs
  | _, _, _ => false

/-- All terms are constants declared in one uninterpreted sort. -/
def sameSortConstants (decls : Declarations) : List SE → Bool
  | .atom x :: rest =>
    match decls.lookup x with
    | some sort => rest.all fun | .atom y => decls.lookup y == some sort | _ => false
    | none => false
  | _ => false

/-- Function symbols with a fixed meaning that congruence may rewrite under: `not`, `and` and
`or` over Boolean arguments, and binary `=` over Boolean arguments or over constants of one
sort. -/
def congSymbol (decls : Declarations) : String → List SE → List SE → Bool
  | "not", [a], [b] => boolean decls a && boolean decls b
  | "and", as, bs | "or", as, bs => as.all (boolean decls) && bs.all (boolean decls)
  | "=", [a₁, a₂], [b₁, b₂] =>
    [a₁, a₂, b₁, b₂].all (boolean decls) || sameSortConstants decls [a₁, a₂, b₁, b₂]
  | _, _, _ => false

/-- Congruence: `(= (f a₁ … aₙ) (f b₁ … bₙ))` from the unit premises `(= aᵢ bᵢ)`. -/
def checkCong (decls : Declarations) (premises : List Clause) (conclusion : Clause) : Bool :=
  match conclusion with
  | [.list [.atom "=", .list (.atom f :: as), .list (.atom g :: bs)]] =>
    decide (g = f) && congSymbol decls f as bs && congPremises premises as bs
  | _ => false

/-- The tautology `(not (= a b)), a, (not b)` for Boolean `a` and `b`. -/
def checkEquivPos1 (decls : Declarations) (premises : List Clause) (conclusion : Clause) : Bool :=
  match premises, conclusion with
  | [], [.list [.atom "not", .list [.atom "=", a, b]], a', .list [.atom "not", b']] =>
    boolean decls a && boolean decls b && decide (a' = a ∧ b' = b)
  | _, _ => false

/-- The tautology `(not (= a b)), (not a), b` for Boolean `a` and `b`. -/
def checkEquivPos2 (decls : Declarations) (premises : List Clause) (conclusion : Clause) : Bool :=
  match premises, conclusion with
  | [], [.list [.atom "not", .list [.atom "=", a, b]], .list [.atom "not", a'], b'] =>
    boolean decls a && boolean decls b && decide (a' = a ∧ b' = b)
  | _, _ => false

/-- The supported RARE rewrites: `eq-refl` with argument `t` concludes `(= (= t t) true)`. -/
def checkRewrite (decls : Declarations) (name : String) (args : List SE)
    (premises : List Clause) (conclusion : Clause) : Bool :=
  match name, args, premises with
  | "eq-refl", [t], [] =>
    boolean decls (.atom "true") && decide (conclusion = [equal (equal t t) (.atom "true")])
  | _, _, _ => false

mutual

/-- The value of a closed term built from `true`, `false`, `not`, `and` and `or`. -/
def ground : SE → Option Bool
  | .atom "true" => some true
  | .atom "false" => some false
  | .list [.atom "not", a] => (! ·) <$> ground a
  | .list (.atom "and" :: as) => groundAll as
  | .list (.atom "or" :: as) => groundAny as
  | _ => none

def groundAll : List SE → Option Bool
  | [] => some true
  | a :: as => do return (← ground a) && (← groundAll as)

def groundAny : List SE → Option Bool
  | [] => some false
  | a :: as => do return (← ground a) || (← groundAny as)

end

/-- The literal `true` or `false`. -/
def boolLiteral : Bool → SE
  | true => .atom "true"
  | false => .atom "false"

/-- Evaluation of a closed Boolean term: no premises and the unit `(= t v)` with the value `v`
of `t`. Neither `t` nor the literal may be a declared constant. -/
def checkEvaluate (decls : Declarations) (premises : List Clause) (conclusion : Clause) : Bool :=
  match premises, conclusion with
  | [], [.list [.atom "=", t, v]] =>
    match ground t with
    | some b => boolean decls t && boolean decls v && decide (v = boolLiteral b)
    | none => false
  | _, _ => false

def system (decls : Declarations) : DerivationSystem Clause where
  Rule := Rule
  Instance r ps c := match r with
    | .propositional p => Resolution.system.Instance p ps c
    | .notSymm => checkNotSymm decls ps c = true
    | .trans => checkTrans decls ps c = true
    | .refl => checkRefl ps c = true
    | .cong => checkCong decls ps c = true
    | .equivPos1 => checkEquivPos1 decls ps c = true
    | .equivPos2 => checkEquivPos2 decls ps c = true
    | .rewrite name args => checkRewrite decls name args ps c = true
    | .evaluate => checkEvaluate decls ps c = true

instance (decls : Declarations) : ∀ r ps c, Decidable ((system decls).Instance r ps c)
  | .propositional r, ps, c =>
    (inferInstance : ∀ p ps c, Decidable (Resolution.system.Instance p ps c)) r ps c
  | .notSymm, ps, c => inferInstanceAs (Decidable (checkNotSymm decls ps c = true))
  | .trans, ps, c => inferInstanceAs (Decidable (checkTrans decls ps c = true))
  | .refl, ps, c => inferInstanceAs (Decidable (checkRefl ps c = true))
  | .cong, ps, c => inferInstanceAs (Decidable (checkCong decls ps c = true))
  | .equivPos1, ps, c => inferInstanceAs (Decidable (checkEquivPos1 decls ps c = true))
  | .equivPos2, ps, c => inferInstanceAs (Decidable (checkEquivPos2 decls ps c = true))
  | .rewrite name args, ps, c =>
    inferInstanceAs (Decidable (checkRewrite decls name args ps c = true))
  | .evaluate, ps, c => inferInstanceAs (Decidable (checkEvaluate decls ps c = true))

/-- Check proof lines against these assertions and require a final empty clause. -/
def finish (decls : Declarations) (assertions : List SE) (lines : List (Line Rule Clause)) : Bool :=
  decide ((decls.map Prod.fst).Nodup) && allFormulas decls assertions &&
    (system decls).checkLines (assertions.map ([·])) [] lines &&
    decide ((lines.getLast?.map Line.concl) = some [])

end Silmaril.Consequence.Resolution.RigidEquality
