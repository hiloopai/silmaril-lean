module

public import Silmaril.Logic.Temporal.TLA.Smt.Integer.Leaf.Thms
public import Silmaril.ProofFormats.TLA.Integer.Examples
public import Silmaril.Logic.Temporal.TLA.Smt.Integer.Source.Leaf.Defs
import Silmaril.Logic.LinArith.Integer.Thms
import Silmaril.Logic.SAT.LRAT.Thms
import Lean
import all Silmaril.Logic.Temporal.TLA.Resolution.Names
public meta import Silmaril.ProofFormats.TLA.Integer.Examples
public meta import Silmaril.Logic.Temporal.TLA.Smt.Integer.Source.Leaf.Defs
public meta import Lean

/-! # A `BY ONLY` leaf of a parsed integer TLA+ theorem, certified from its usable context

The theorem `Gap` below states more than its proof uses. Its leaf
`BY ONLY Gap!Lower, Gap!Upper, Width, Small` cites two labelled hypotheses and two named
module assumptions. The compiled front end `Source.Leaf.leaf` returns the theorem's context,
goal and citations; the result is quoted here. From the quoted leaf the kernel computes:

* the usable fact context (`ByOnly.usable`): `Width`, `Small`, the three `NEW` domain
  formulas, `Lower` and `Upper`. The uncited assumption `Spare`, the uncited `Noise` and the
  unlabelled `x = y` are dropped;
* the typing from that context alone (`d` is typed by the cited `Width`), the typed UFLIA
  problem, its atom table and direct CNF;
* the Farkas check of the integer lemma `¬(x < y) ∨ ¬(y < x + d) ∨ ¬(d ≤ 1)` and the LRAT
  check of the exact strengthened CNF.

`leaf_valid` is the leaf judgment and `gap` the theorem's judgment, for every policy, through
`Leaf.Certificate.valid_of_lrat`. The lemma needs integrality (`x = 0, y = 1/2, d = 1`).
The whole theorem is outside the typed fragment (`Noise` uses `*`), so the unscoped path of
`Integer.Examples` refuses it: only the selection makes it certifiable.

Controls: a missing label, a hypothesis of another theorem, an unknown assumption, an
uncited domain fact, a cited fact outside the fragment, an uncited hypothesis, an altered
hypothesis, certificates bound to another obligation, and the proof forms the front end
leaves unresolved (`OMITTED`, `OBVIOUS`, a missing proof, plain `BY`, `DEF`, a structured
proof, a theorem citation, a definition or directive in scope).
-/

namespace Silmaril.ProofFormats.TLA.Integer.Leaf.Examples

open Silmaril.Logic.Temporal.TLA
open Smt.Integer Smt.Integer.Leaf DataElab DataElab.Tagged Resolution
open LeafScope (Origin Citation)
open Silmaril.Logic.Smt.DPLLT.Clausification.Direct (sameAtoms)
open Silmaril.Logic.Smt.DPLLT (Arith.Certificate Arith.checkClause Arith.trailRows Arith.negation
  Clause)
open Silmaril.Logic.SAT (CNF Assignment LRAT.Step LRAT.check LRAT.check_sound)

universe u

@[expose] public def source : String := r"---- MODULE ScopedGap ----
EXTENDS Integers
CONSTANT d
ASSUME Width == d \in Int
ASSUME Small == d <= 1
ASSUME Spare == d = 0

THEOREM Gap == ASSUME NEW x \in Int, NEW y \in Int, NEW flag \in BOOLEAN,
                      Lower :: x < y \/ flag,
                      Upper :: y < x + d \/ flag,
                      Noise :: x * y # 7,
                      x = y
               PROVE  flag
BY ONLY Gap!Lower, Gap!Upper, Width, Small
===="

meta section

open Lean

def quoteOrigin : Origin → Expr
  | .domain => mkConst ``LeafScope.Origin.domain
  | .hypothesis label => mkApp (mkConst ``LeafScope.Origin.hypothesis) (toExpr label)
  | .assumption name => mkApp (mkConst ``LeafScope.Origin.assumption) (toExpr name)
  | .step level label => mkApp2 (mkConst ``LeafScope.Origin.step) (toExpr level) (toExpr label)
  | .sufficient => mkConst ``LeafScope.Origin.sufficient
  | .assumed => mkConst ``LeafScope.Origin.assumed
  | .condition level label =>
    mkApp2 (mkConst ``LeafScope.Origin.condition) (toExpr level) (toExpr label)
  | .branch level label => mkApp2 (mkConst ``LeafScope.Origin.branch) (toExpr level) (toExpr label)
  | .antecedent => mkConst ``LeafScope.Origin.antecedent
  | .had => mkConst ``LeafScope.Origin.had
  | .namedHad level label =>
    mkApp2 (mkConst ``LeafScope.Origin.namedHad) (toExpr level) (toExpr label)
  | .namedSufficient level label =>
    mkApp2 (mkConst ``LeafScope.Origin.namedSufficient) (toExpr level) (toExpr label)

def quoteCitation : Citation → Expr
  | .hypothesis owner label => mkApp2 (mkConst ``LeafScope.Citation.hypothesis) (toExpr owner) (toExpr label)
  | .assumption name => mkApp (mkConst ``LeafScope.Citation.assumption) (toExpr name)
  | .step level label => mkApp2 (mkConst ``LeafScope.Citation.step) (toExpr level) (toExpr label)
  | .condition level label =>
    mkApp2 (mkConst ``LeafScope.Citation.condition) (toExpr level) (toExpr label)
  | .branch level label =>
    mkApp2 (mkConst ``LeafScope.Citation.branch) (toExpr level) (toExpr label)
  | .antecedent => mkConst ``LeafScope.Citation.antecedent
  | .namedHad level label =>
    mkApp2 (mkConst ``LeafScope.Citation.namedHad) (toExpr level) (toExpr label)
  | .namedSufficient level label =>
    mkApp2 (mkConst ``LeafScope.Citation.namedSufficient) (toExpr level) (toExpr label)

/-- Run the compiled leaf front end and quote the leaf it returns. -/
public def quoteLeaf (text : String) (name : String := "Gap") : Elab.Term.TermElabM Expr := do
  let leaf ← ofExcept ((Smt.Integer.Source.Leaf.leaf text name).mapError reprStr)
  let facts ← leaf.statement.facts.mapM fun f => do
    return mkApp2 (mkConst ``Smt.Integer.Leaf.Fact.mk) (quoteOrigin f.origin)
      (← Integer.Examples.quoteTerm f.term)
  let facts ← Meta.mkListLit (mkConst ``Smt.Integer.Leaf.Fact) facts
  let statement := mkApp3 (mkConst ``Statement.mk) (toExpr leaf.statement.name) facts
    (← Integer.Examples.quoteTerm leaf.statement.goal)
  let citations ← Meta.mkListLit (mkConst ``LeafScope.Citation) (leaf.citations.map quoteCitation)
  return mkApp2 (mkConst ``ByOnly.mk) statement citations

public def quoteEditedLeaf (text old new : String) : Elab.Term.TermElabM Expr := do
  quoteLeaf (← Integer.Examples.edit text old new)

deriving instance ToExpr for Smt.Integer.Source.Leaf.Unresolved

/-- The front end's status for `source` with each exact substring replaced in turn;
elaboration fails if it returns a leaf or refuses for another reason. -/
public def unresolvedEdits (text : String) (edits : List (String × String)) :
    Elab.Term.TermElabM Expr := do
  let text ← edits.foldlM (fun text (old, new) => Integer.Examples.edit text old new) text
  match Smt.Integer.Source.Leaf.leaf text "Gap" with
  | .error (.unresolved status) => return toExpr status
  | .error e => throwError "unexpected refusal: {reprStr e}"
  | .ok _ => throwError "expected the front end to leave the proof unresolved"

end

set_option maxRecDepth 8192

/-- The `Gap` leaf, exactly as the front end returns it. -/
@[expose] public def leaf : ByOnly := by_elab quoteLeaf source

/-! ## The usable fact context -/

/-- The theorem's context: three module assumptions, three `NEW` domains and four
hypotheses. -/
example : leaf.statement.facts.map (·.origin) =
    [.assumption (some "Width"), .assumption (some "Small"), .assumption (some "Spare"),
      .domain, .domain, .domain, .hypothesis (some "Lower"), .hypothesis (some "Upper"),
      .hypothesis (some "Noise"), .hypothesis none] := by decide +kernel

/-- `BY ONLY` keeps the cited facts and the `NEW` domains, in source order. -/
example : leaf.usable.map (·.origin) =
    [.assumption (some "Width"), .assumption (some "Small"), .domain, .domain, .domain,
      .hypothesis (some "Lower"), .hypothesis (some "Upper")] := by decide +kernel

example : leaf.check.isOk = true := by decide +kernel

/-- The encoder's diagnostic for an obligation, if it refuses. -/
def refusal (o : Obligation) : Option Smt.Integer.Error :=
  match encode o with
  | .ok _ => none
  | .error e => some e

/-- The leaf's diagnostic, if it is not admitted. -/
def leafRefusal (leaf : ByOnly) : Option Leaf.Error :=
  match leaf.admit with
  | .ok _ => none
  | .error e => some e

/-- The unscoped judgment of the whole theorem is outside the fragment: `Noise` uses `*`. -/
example : refusal leaf.statement.obligation = some (.unsupportedHypothesis 8) := by
  decide +kernel

@[expose] public def admitted : Admitted := leaf.admit.toOption.get (by decide +kernel)

theorem ok_get {ε α : Type} {e : Except ε α} (h : e.toOption.isSome) :
    e = .ok (e.toOption.get h) := by
  cases e with
  | ok => rfl
  | error => simp [Except.toOption] at h

public theorem admit_eq : leaf.admit = .ok admitted := ok_get _

/-- Typing from the usable context: `d`, `x`, `y` are integers and `flag` is Boolean. -/
example : admitted.problem.context.map (·.2) = [.int, .int, .int, .bool] := by decide +kernel

/-- Variables `1`–`4` are `d ≤ 1`, `x < y`, `flag` and `y < x + d`; `5` and `6` name the two
disjunctions; the last clause is the negated goal. -/
@[expose] public def directCnf : CNF :=
  [[1], [-5, 2, 3], [5, -2], [5, -3], [5], [-6, 4, 3], [6, -4], [6, -3], [6], [-3]]

public theorem direct_cnf : admitted.encoding.cnf = directCnf := by decide +kernel

public theorem direct_atoms : sameAtoms atomTest admitted.encoding.atoms.formulas.toList
    [mkLe (intConst 0) (Silmaril.Logic.Smt.Uflia.Term.integer 1), mkLt (intConst 1) (intConst 2),
      boolConst 3, mkLt (intConst 2) (mkAdd (intConst 1) (intConst 0))] = true := by
  decide +kernel

/-! ## Certificates bound to the leaf -/

/-- `¬(x < y) ∨ ¬(y < x + d) ∨ ¬(d ≤ 1)` over the computed table. -/
@[expose] public def integral : Clause admitted.encoding.atoms :=
  [⟨⟨1, by decide +kernel⟩, false⟩, ⟨⟨3, by decide +kernel⟩, false⟩,
    ⟨⟨0, by decide +kernel⟩, false⟩]

@[expose] public def certificate : Certificate leaf := .ofAdmit admit_eq [integral]

/-- Farkas weights for `x - y ≤ -1`, `y - x - d ≤ -1` and `d ≤ 1`. -/
@[expose] public def weights : Arith.Certificate := .farkas [1, 1, 1]

/-- One RUP step: `¬flag` (10) and gate `5` (5, 2) give `x < y`; gate `6` (9, 6) gives
`y < x + d`; `d ≤ 1` is unit (1); the lemma (11) is then falsified. -/
@[expose] public def refutation : List LRAT.Step := [.add 12 [] [10, 5, 2, 9, 6, 1, 11]]

public theorem integral_checks : Arith.checkClause leafKey _ integral weights = true := by
  decide +kernel

public theorem refutation_checks : LRAT.check certificate.input.cnf refutation = true := by
  decide +kernel

/-- The leaf: its usable facts entail its goal, in every policy. -/
public theorem leaf_valid (policy : Policy.{u}) : leaf.Valid policy :=
  certificate.valid_of_lrat
    (fun _ hC => ⟨weights, (List.mem_singleton.mp hC) ▸ integral_checks⟩)
    refutation refutation_checks policy

/-- The parsed theorem, from its certified leaf. -/
public theorem gap (policy : Policy.{u}) : leaf.statement.obligation.Valid policy :=
  ByOnly.valid_statement (leaf_valid policy)

/-- The Boolean abstraction of the leaf alone is satisfiable (all atoms and gates true except
`flag`), so no LRAT proof refutes it without the integer lemma. -/
@[expose] public def abstractModel : Assignment := fun v => v ∈ [1, 2, 4, 5, 6]

public theorem erased_rejects (proof : List LRAT.Step) :
    LRAT.check admitted.encoding.cnf proof = false :=
  Bool.eq_false_iff.mpr fun h => by
    simpa [show admitted.encoding.cnf.eval abstractModel = true by decide +kernel] using
      LRAT.check_sound h abstractModel

/-! ## Controls: citations and the usable context -/

/-- A misspelt label names no fact: the leaf is refused, not certified from fewer facts. -/
@[expose] public def misspelt : ByOnly := by_elab quoteEditedLeaf source "Gap!Upper," "Gap!Uper,"

example : leafRefusal misspelt = some (.unresolved (.hypothesis "Gap" "Uper")) := by
  decide +kernel

/-- A label of another theorem is not a fact of `Gap`. -/
@[expose] public def foreign : ByOnly := by_elab quoteEditedLeaf source "Gap!Upper," "Other!Upper,"

example : leafRefusal foreign = some (.unresolved (.hypothesis "Other" "Upper")) := by
  decide +kernel

/-- The theorem's own name is not a fact of its proof. -/
@[expose] public def selfCited : ByOnly :=
  by_elab quoteEditedLeaf source "BY ONLY Gap!Lower," "BY ONLY Gap, Gap!Lower,"

example : leafRefusal selfCited = some (.unresolved (.assumption "Gap")) := by decide +kernel

/-- An unknown assumption name. -/
@[expose] public def unknown : ByOnly := by_elab quoteEditedLeaf source ", Small\n" ", Smal\n"

example : leafRefusal unknown = some (.unresolved (.assumption "Smal")) := by decide +kernel

/-- Without `Width`, `d` has no sort in the usable context, although the theorem's context
types it: `Small` (now the first usable fact) is refused. -/
@[expose] public def untyped : ByOnly :=
  by_elab quoteEditedLeaf source "Gap!Upper, Width, Small" "Gap!Upper, Small"

example : untyped.usable.length = 6 := by decide +kernel
example : leafRefusal untyped = some (.encoding (.unsupportedHypothesis 0)) := by decide +kernel

/-- Citing `Noise` brings `*` into the usable context, which the encoder refuses. -/
@[expose] public def noisy : ByOnly :=
  by_elab quoteEditedLeaf source "Width, Small\n" "Width, Small, Gap!Noise\n"

example : leafRefusal noisy = some (.encoding (.unsupportedHypothesis 7)) := by decide +kernel

/-! ## Controls: bindings and changed sources -/

/-- A Boolean test that tells two leaf obligations apart: whether the encoding of the
obligation has the atom table of `admitted`. -/
def sameTable : Except Leaf.Error Obligation → Bool
  | .ok o =>
    match encode o with
    | .ok p => sameAtoms atomTest
        (Silmaril.Logic.Smt.DPLLT.Clausification.Direct.encode (some atomTest) p.assertions).atoms.formulas.toList
        admitted.encoding.atoms.formulas.toList
    | .error _ => false
  | .error _ => false

theorem unbound {r : Except Leaf.Error Obligation} {o : Obligation}
    (differs : sameTable r = false) (same : sameTable (.ok o) = true) : r ≠ .ok o := by
  rintro rfl
  simp_all

/-- Without `Gap!Lower` the leaf is admitted, but the certificate of `leaf` cannot be bound
to it. The leaf is in fact invalid: `x = y = 0, d = 1, flag = FALSE`. -/
@[expose] public def weaker : ByOnly :=
  by_elab quoteEditedLeaf source "BY ONLY Gap!Lower, " "BY ONLY "

example : weaker.usable.length = 6 := by decide +kernel

public theorem weaker_unbound : weaker.obligation ≠ .ok certificate.input.admitted.obligation :=
  unbound (by decide +kernel) (by decide +kernel)

/-- `y < x + d + 1` in place of `y < x + d`: the same table shape and CNF, but a different
atom, so the certificate is not bound to it, and its lemma has the integer counterexample
`x = 0, y = 1, d = 1`. -/
@[expose] public def widened : ByOnly :=
  by_elab quoteEditedLeaf source "y < x + d \\/" "y < x + d + 1 \\/"

@[expose] public def widenedAdmitted : Admitted := widened.admit.toOption.get (by decide +kernel)

example : widenedAdmitted.encoding.cnf = directCnf := by decide +kernel

public theorem widened_unbound :
    widened.obligation ≠ .ok certificate.input.admitted.obligation :=
  unbound (by decide +kernel) (by decide +kernel)

public theorem widened_rejects (c : Arith.Certificate) :
    Arith.checkClause leafKey widenedAdmitted.encoding.atoms
      [⟨⟨1, by decide +kernel⟩, false⟩, ⟨⟨3, by decide +kernel⟩, false⟩,
        ⟨⟨0, by decide +kernel⟩, false⟩] c = false := by
  simp only [Arith.checkClause, show Arith.trailRows leafKey widenedAdmitted.encoding.atoms
    (Arith.negation [⟨⟨1, by decide +kernel⟩, false⟩, ⟨⟨3, by decide +kernel⟩, false⟩,
      ⟨⟨0, by decide +kernel⟩, false⟩]) = some [⟨[(1, 1), (2, -1)], -1⟩, ⟨[(2, 1), (1, -1), (0, -1)], 0⟩, ⟨[(0, 1)], 1⟩] by
      decide +kernel]
  exact Bool.eq_false_iff.mpr fun h => Silmaril.Logic.Smt.DPLLT.Arith.Certificate.check_sound h
    (Silmaril.Logic.LinArith.Integer.checkAssignment_sound (x := fun j => [1, 0, 1].getD j 0) (by decide))

/-- The whole-theorem obligation, and the parsed `IntegralGap` obligation of the unscoped
bridge, are not this leaf's obligation. -/
public theorem unscoped_unbound : leaf.obligation ≠ .ok leaf.statement.obligation := fun h => by
  have := congrArg (fun r : Except Leaf.Error Obligation => r.toOption.map (·.hypotheses.length)) h
  revert this
  decide +kernel

public theorem integralGap_unbound :
    leaf.obligation ≠ .ok Integer.Examples.input.admitted.obligation := fun h => by
  have := congrArg (fun r : Except Leaf.Error Obligation => r.toOption.map (·.hypotheses.length)) h
  revert this
  decide +kernel

/-! ## Controls: proofs the front end leaves unresolved -/

open Smt.Integer.Source.Leaf (Unresolved)

def proofText : String := "BY ONLY Gap!Lower, Gap!Upper, Width, Small"

example : (by_elab unresolvedEdits source [(proofText, "OMITTED")] : Unresolved) = .omitted := rfl
example : (by_elab unresolvedEdits source [(proofText, "OBVIOUS")] : Unresolved) = .obvious := rfl
example : (by_elab unresolvedEdits source [(proofText, "")] : Unresolved) = .missing := rfl
example : (by_elab unresolvedEdits source [("BY ONLY Gap!Lower", "BY Gap!Lower")] : Unresolved) =
    .notOnly := rfl
example : (by_elab unresolvedEdits source [(", Small\n", ", Small DEF Spare\n")] : Unresolved) =
    .definitions := rfl
example : (by_elab unresolvedEdits source [(proofText, "<1> QED BY ONLY Gap!Lower, Gap!Upper, Width, Small")]
    : Unresolved) = .steps := rfl
/-- An earlier theorem is a statement this seam has not proved, even with a proof. -/
example : (by_elab unresolvedEdits source [("\nTHEOREM Gap", "\nTHEOREM Bounded == d <= 1 OMITTED\nTHEOREM Gap"),
    (", Small\n", ", Bounded\n")] : Unresolved) = .theoremCitation "Bounded" := rfl
/-- An operator definition in scope would be unfolded by lowering whether or not the leaf
names it in `DEF`. -/
example : (by_elab unresolvedEdits source [("\nTHEOREM Gap", "\nNext(a) == a + d\nTHEOREM Gap"),
    ("y < x + d \\/", "y < Next(x) \\/")] : Unresolved) = .inScope 4 := rfl
/-- A module `USE` before the theorem. -/
example : (by_elab unresolvedEdits source [("\nTHEOREM Gap", "\nUSE Spare\nTHEOREM Gap")] : Unresolved) =
    .inScope 4 := rfl

end Silmaril.ProofFormats.TLA.Integer.Leaf.Examples
