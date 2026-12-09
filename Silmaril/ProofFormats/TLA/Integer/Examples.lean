module

public import Silmaril.Logic.Temporal.TLA.Smt.Integer.Thms
import Silmaril.Logic.LinArith.Integer.Thms
import Silmaril.Logic.SAT.LRAT.Thms
import Lean
import all Silmaril.Logic.Temporal.TLA.Resolution.Names
public meta import Silmaril.Logic.Temporal.TLA.Smt.Integer.Source.Defs
public meta import Lean

/-! # A parsed integer TLA+ theorem closed by the typed mixed checker

The theorem `Gap` below is parsed, resolved against the attested pinned `Naturals`/`Integers`
signatures and lowered by `Smt.Integer.Source.obligation`; the lowered terms are quoted here.
From the quoted obligation the kernel computes, with `decide +kernel`:

* the typing context from the `NEW … \in Int` and `NEW … \in BOOLEAN` hypotheses, and the
  typed UFLIA problem `(x < y ∨ flag) ∧ (y < x + 1 ∨ flag) ∧ ¬flag` (`admit`);
* its atom table `x < y`, `flag`, `y < x + 1` and DIMACS CNF (`Clausification.Direct.encode`);
* the Farkas check of the integer lemma `¬(x < y) ∨ ¬(y < x + 1)` over that table;
* the LRAT check of the exact strengthened CNF.

`gap` then holds for every tagged-value policy, by `Input.valid_of_lrat`: the composed
`SoundReduction` from the source judgment through `Mixed.clausifiedReduction`. The lemma needs
integrality (`x = 0, y = 1/2` satisfies both comparisons over the rationals), and the Boolean
abstraction alone is satisfiable, so neither the theory nor the propositional half closes the
obligation by itself. No solver verdict is used.

Controls: altered certificates, a changed comparison, a dropped hypothesis, non-integer and
look-alike domain evidence, a sort clash, and operators outside the admitted pinned identities.
-/

namespace Silmaril.ProofFormats.TLA.Integer.Examples

open Silmaril.Logic.Temporal.TLA
open Smt.Integer DataElab DataElab.Tagged Resolution
open Silmaril.Logic.Smt.DPLLT.Clausification.Direct (sameAtoms)
open Silmaril.Logic.Smt.DPLLT (Arith.Certificate Arith.checkClause Arith.trailRows Arith.negation
  Clause)
open Silmaril.Logic.SAT (CNF Assignment LRAT.Step LRAT.check LRAT.check_sound)

universe u

@[expose] public def source : String := r"---- MODULE IntegralGap ----
EXTENDS Integers

THEOREM Gap == ASSUME NEW x \in Int, NEW y \in Int, NEW flag \in BOOLEAN,
                      x < y \/ flag,
                      y < x + 1 \/ flag
               PROVE  flag
===="

meta section

open Lean

deriving instance ToExpr for Resolution.Fixity
deriving instance ToExpr for Resolution.Name
deriving instance ToExpr for Resolution.Step
deriving instance ToExpr for Resolution.Site
deriving instance ToExpr for Resolution.BindingId
deriving instance ToExpr for DataElab.Logic

/-- Quote a lowered term of the admitted shapes; anything else stops elaboration. -/
public partial def quoteTerm (t : Smt.Integer.Term) : Elab.Term.TermElabM Expr := do
  let sig := mkConst ``IntegerSource.signature
  let node := fun ctor args => mkAppN (mkApp2 (mkConst ctor) sig (mkConst ``Fragment.core)) args
  match t with
  | .rigid id => return node ``DataElab.Term.rigid #[toExpr id]
  | .numeral n => return node ``DataElab.Term.numeral #[toExpr n]
  | .boolean b => return node ``DataElab.Term.boolean #[toExpr b]
  | .booleanSet => return node ``DataElab.Term.booleanSet #[]
  | .enum items =>
    return node ``DataElab.Term.enum #[← Meta.mkListLit
      (mkApp2 (mkConst ``DataElab.Term) sig (mkConst ``Fragment.core)) (← items.mapM quoteTerm)]
  | .mem negated l r =>
    return node ``DataElab.Term.mem #[toExpr negated, ← quoteTerm l, ← quoteTerm r]
  | .eq negated l r =>
    return node ``DataElab.Term.eq #[toExpr negated, ← quoteTerm l, ← quoteTerm r]
  | .not t => return node ``DataElab.Term.not #[← quoteTerm t]
  | .logic op l r =>
    return node ``DataElab.Term.logic #[toExpr op, ← quoteTerm l, ← quoteTerm r]
  | .external id arity _ args =>
    let key := toExpr id
    let admitted ← Meta.mkEq (mkApp sig key) (toExpr (some arity))
    let proof ← Elab.Term.elabTerm (← `(by decide)) (some admitted)
    let values ← Meta.mkListLit (mkApp2 (mkConst ``DataElab.Term) sig (mkConst ``Fragment.core))
      (← args.mapM quoteTerm)
    return node ``DataElab.Term.external #[key, toExpr arity, proof, values]
  | _ => throwError "unexpected lowered term: {reprStr t}"

/-- Run the compiled front end and quote the obligation it returns. -/
public def quoteObligation (text : String) (name : String) : Elab.Term.TermElabM Expr := do
  let o ← ofExcept ((Source.obligation text name).mapError reprStr)
  let hypotheses ← Meta.mkListLit (mkConst ``Smt.Integer.Term) (← o.hypotheses.mapM quoteTerm)
  return mkApp2 (mkConst ``Obligation.mk) hypotheses (← quoteTerm o.goal)

/-- The text with one exact substring replaced; elaboration fails if it does not occur. -/
public def edit (text old new : String) : Elab.Term.TermElabM String := do
  unless (text.splitOn old).length == 2 do throwError "expected one occurrence of {old}"
  return text.replace old new

public def quoteEdited (text old new : String) : Elab.Term.TermElabM Expr := do
  quoteObligation (← edit text old new) "Gap"

end

set_option maxRecDepth 8192

/-- The lowered `Gap` obligation, exactly as the front end returns it. -/
@[expose] public def obligation : Obligation := by_elab quoteObligation source "Gap"

/-- The kernel admits it: `encode` succeeds on the quoted terms. -/
@[expose] public def admitted : Admitted := (admit obligation).toOption.get (by decide +kernel)

/-- Three domain hypotheses: two integer constants and one Boolean constant, by declaration
identity. -/
example : (context obligation.hypotheses).map (·.2) = [.int, .int, .bool] ∧
    obligation.hypotheses.length = 5 := by decide +kernel

/-- The typed problem: the two disjunctions, then the negated goal. -/
example : sameAtoms atomTest admitted.problem.assertions
    [mkOr (mkLt (intConst 0) (intConst 1)) (boolConst 2),
      mkOr (mkLt (intConst 1) (mkAdd (intConst 0) (Silmaril.Logic.Smt.Uflia.Term.integer 1)))
        (boolConst 2),
      mkNot (boolConst 2)] = true := by decide +kernel

/-- The DIMACS CNF of the direct encoding: variables `1, 2, 3` are `x < y`, `flag`,
`y < x + 1`; `4` and `5` name the two disjunctions; the last clause is the negated goal. -/
@[expose] public def directCnf : CNF :=
  [[-4, 1, 2], [4, -1], [4, -2], [4], [-5, 3, 2], [5, -3], [5, -2], [5], [-2]]

public theorem direct_cnf : admitted.encoding.cnf = directCnf := by decide +kernel

public theorem direct_atoms : sameAtoms atomTest admitted.encoding.atoms.formulas.toList
    [mkLt (intConst 0) (intConst 1), boolConst 2,
      mkLt (intConst 1) (mkAdd (intConst 0) (Silmaril.Logic.Smt.Uflia.Term.integer 1))] = true := by
  decide +kernel

/-- `¬(x < y) ∨ ¬(y < x + 1)` over the computed table. -/
@[expose] public def integral : Clause admitted.encoding.atoms :=
  [⟨⟨0, by decide +kernel⟩, false⟩, ⟨⟨2, by decide +kernel⟩, false⟩]

@[expose] public def input : Input := ⟨admitted, [integral]⟩

/-- Farkas weights for `x - y ≤ -1` and `y - x - 1 ≤ -1`. -/
@[expose] public def weights : Arith.Certificate := .farkas [1, 1]

/-- One RUP step: `¬flag` (9) and gate `4` (4) give `x < y` (1); gate `5` (8) gives `y < x + 1`
(5); the lemma (10) is then falsified. -/
@[expose] public def refutation : List LRAT.Step := [.add 11 [] [9, 4, 1, 8, 5, 10]]

public theorem integral_checks : Arith.checkClause leafKey _ integral weights = true := by
  decide +kernel

public theorem refutation_checks : LRAT.check input.cnf refutation = true := by decide +kernel

/-- The parsed theorem holds in every policy of the tagged integer interpretation. -/
public theorem gap (policy : Policy.{u}) : obligation.Valid policy :=
  Input.valid_of_lrat input
    (fun _ hC => ⟨weights, (List.mem_singleton.mp hC) ▸ integral_checks⟩)
    refutation refutation_checks policy

/-! ## The Boolean erasure alone does not close it -/

/-- Both comparisons and both gates true, `flag` false. -/
@[expose] public def abstractModel : Assignment := fun v => v ∈ [1, 3, 4, 5]

public theorem erased_sat : admitted.encoding.cnf.eval abstractModel = true := by decide +kernel

/-- No LRAT proof refutes the encoding without the integer lemma. -/
public theorem erased_rejects (proof : List LRAT.Step) :
    LRAT.check admitted.encoding.cnf proof = false :=
  Bool.eq_false_iff.mpr fun h => by simpa [erased_sat] using LRAT.check_sound h abstractModel

example : LRAT.check admitted.encoding.cnf refutation = false := by decide +kernel

/-! ## Altered certificates -/

example : Arith.checkClause leafKey _ integral (.farkas [1, 2]) = false := by decide +kernel
example : Arith.checkClause leafKey _ integral (.farkas [1]) = false := by decide +kernel
example : LRAT.check input.cnf [.add 11 [] [9, 4, 1, 8, 10]] = false := by decide +kernel
example : LRAT.check input.cnf [] = false := by decide +kernel

/-- `¬(x < y)` alone has the integer counterexample `x = 0, y = 1`: no certificate. -/
public theorem weaker_rejects (c : Arith.Certificate) :
    Arith.checkClause leafKey admitted.encoding.atoms [⟨⟨0, by decide +kernel⟩, false⟩] c = false := by
  simp only [Arith.checkClause, show Arith.trailRows leafKey admitted.encoding.atoms
    (Arith.negation [⟨⟨0, by decide +kernel⟩, false⟩]) = some [⟨[(0, 1), (1, -1)], -1⟩] by
      decide +kernel]
  exact Bool.eq_false_iff.mpr fun h => Silmaril.Logic.Smt.DPLLT.Arith.Certificate.check_sound h
    (Silmaril.Logic.LinArith.Integer.checkAssignment_sound (x := fun j => j) (by decide))

/-! ## Changed source -/

/-- `y < x + 2` in place of `y < x + 1`. -/
@[expose] public def widened : Obligation := by_elab quoteEdited source "y < x + 1" "y < x + 2"

@[expose] public def widenedAdmitted : Admitted := (admit widened).toOption.get (by decide +kernel)

/-- The same table positions and CNF shape, so the same hints would refute it, but the
lemma's negation `x - y ≤ -1, y - x ≤ 1` has the integer solution `x = 0, y = 1`: no
certificate is accepted for it. -/
example : widenedAdmitted.encoding.cnf = directCnf := by decide +kernel

public theorem widened_rejects (c : Arith.Certificate) :
    Arith.checkClause leafKey widenedAdmitted.encoding.atoms
      [⟨⟨0, by decide +kernel⟩, false⟩, ⟨⟨2, by decide +kernel⟩, false⟩] c = false := by
  simp only [Arith.checkClause, show Arith.trailRows leafKey widenedAdmitted.encoding.atoms
    (Arith.negation [⟨⟨0, by decide +kernel⟩, false⟩, ⟨⟨2, by decide +kernel⟩, false⟩]) =
      some [⟨[(0, 1), (1, -1)], -1⟩, ⟨[(1, 1), (0, -1)], 1⟩] by decide +kernel]
  exact Bool.eq_false_iff.mpr fun h => Silmaril.Logic.Smt.DPLLT.Arith.Certificate.check_sound h
    (Silmaril.Logic.LinArith.Integer.checkAssignment_sound (x := fun j => j) (by decide))

/-- `x <= y` in place of `x < y`: a different atom, and the weights are rejected. -/
@[expose] public def nonStrict : Obligation := by_elab quoteEdited source "x < y \\/" "x <= y \\/"

@[expose] public def nonStrictAdmitted : Admitted :=
  (admit nonStrict).toOption.get (by decide +kernel)

example : Arith.checkClause leafKey nonStrictAdmitted.encoding.atoms
    [⟨⟨0, by decide +kernel⟩, false⟩, ⟨⟨2, by decide +kernel⟩, false⟩] weights = false := by
  decide +kernel

/-- Without the hypothesis `y < x + 1 \/ flag` the CNF changes and the refutation fails. -/
@[expose] public def dropped : Obligation :=
  by_elab quoteEdited source ",\n                      y < x + 1 \\/ flag" ""

@[expose] public def droppedAdmitted : Admitted := (admit dropped).toOption.get (by decide +kernel)

example : droppedAdmitted.encoding.cnf = [[-3, 1, 2], [3, -1], [3, -2], [3], [-2]] := by
  decide +kernel

example : LRAT.check droppedAdmitted.encoding.cnf refutation = false := by decide +kernel

/-! ## Domain evidence and identities -/

/-- The encoder's diagnostic, if it refuses. -/
def refusal (o : Obligation) : Option Error :=
  match encode o with
  | .ok _ => none
  | .error e => some e

/-- `x \in Nat` uses a pinned identity, but not the integer domain: it is neither domain
evidence nor a formula of the fragment, so hypothesis `0` is refused and `x` gets no sort. -/
@[expose] public def natural : Obligation :=
  by_elab quoteEdited source "NEW x \\in Int" "NEW x \\in Nat"

example : refusal natural = some (.unsupportedHypothesis 0) := by decide +kernel

/-- A finite set is not domain evidence either. -/
@[expose] public def finite : Obligation :=
  by_elab quoteEdited source "NEW x \\in Int" "NEW x \\in {0, 1}"

example : refusal finite = some (.unsupportedHypothesis 0) := by decide +kernel

/-- A look-alike `Int`: a module constant of that name, with only `Naturals` extended. The
membership names a rigid constant, not the pinned `Integers` member, so it is refused. -/
@[expose] public def lookalike : Obligation :=
  by_elab do
    quoteObligation (← edit source "EXTENDS Integers" "EXTENDS Naturals\nCONSTANT Int") "Gap"

example : refusal lookalike = some (.unsupportedHypothesis 0) := by decide +kernel

/-- `flag` declared Boolean but compared as an integer: a sort clash is refused. -/
@[expose] public def clash : Obligation :=
  by_elab quoteEdited source "PROVE  flag" "PROVE  flag < x"

example : refusal clash = some .unsupportedGoal := by decide +kernel

/-- `*` is a pinned member outside the admitted operators. -/
@[expose] public def product : Obligation := by_elab quoteEdited source "y < x + 1" "y < x * 1"

example : refusal product = some (.unsupportedHypothesis 4) := by decide +kernel

/-- The quoted `<` re-labelled with the pinned identity of `\div`: refused by identity. -/
example : reifyBool (context obligation.hypotheses)
    (.external (.declared ⟨IntegerSource.naturalsId, [.member 10]⟩) 2 (by decide)
      [.rigid (.declared ⟨"IntegralGap", [.unit 0, .member 0]⟩),
        .rigid (.declared ⟨"IntegralGap", [.unit 2, .member 0]⟩)]) = none := by
  decide +kernel

/-- The same term at the pinned identity of `<` is admitted. -/
example : reifyBool (context obligation.hypotheses)
    (.external (.declared ⟨IntegerSource.naturalsId, [.member 5]⟩) 2 (by decide)
      [.rigid (.declared ⟨"IntegralGap", [.unit 0, .member 0]⟩),
        .rigid (.declared ⟨"IntegralGap", [.unit 2, .member 0]⟩)]) |>.any
      (atomTest.compare (mkLt (intConst 0) (intConst 1))) := by
  decide +kernel

end Silmaril.ProofFormats.TLA.Integer.Examples
