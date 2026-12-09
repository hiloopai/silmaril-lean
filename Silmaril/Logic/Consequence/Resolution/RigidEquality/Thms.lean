module

public import Silmaril.Logic.Consequence.Resolution.RigidEquality.Defs
public import Silmaril.Logic.Consequence.Refutation.Defs
public import Silmaril.Logic.Checker.Defs
import Silmaril.Proofs.Logic.Consequence.Resolution.RigidEquality

public section

namespace Silmaril.Consequence.Resolution.RigidEquality

open Silmaril.Logic.Smt (SE)

/-- The raw assertion denotes the typed SMT equality of the declared operands. -/
theorem holds_eq {decls : Declarations} (model : Model decls) {x y sort : String}
    (hx : decls.lookup x = some sort) (hy : decls.lookup y = some sort) :
    Holds model (eq x y) ↔ model.Holds (atom hx hy).toSmt :=
  Proofs.Logic.Consequence.Resolution.RigidEquality.holds_eq model hx hy

/-- Clause truth of a term is its denotation `eval`, connectives included. -/
theorem holds_iff_eval {decls : Declarations} (model : Model decls) (t : SE) :
    Holds model t ↔ eval model t :=
  Proofs.Logic.Consequence.Resolution.RigidEquality.holds_eval model t

/-- An equality between two Boolean operands denotes their equivalence. -/
theorem eval_equal_boolean {decls : Declarations} (model : Model decls) {a b : SE}
    (ha : boolean decls a = true) (hb : boolean decls b = true) :
    eval model (equal a b) ↔ (eval model a ↔ eval model b) :=
  Proofs.Logic.Consequence.Resolution.RigidEquality.eval_equal_boolean model ha hb

/-- An accepted directed transitivity step preserves typed clause truth. -/
theorem checkTrans_sound {decls : Declarations} (model : Model decls)
    {ps : List Clause} {c : Clause} (checked : checkTrans decls ps c = true)
    (premises : ∀ p ∈ ps, ClauseHolds (valuation model) p) :
    ClauseHolds (valuation model) c :=
  Proofs.Logic.Consequence.Resolution.RigidEquality.checkTrans_sound model checked premises

/-- Every rule, including congruence, the equivalence tautologies, `eq-refl` and evaluation,
preserves clause truth in every typed model. -/
theorem locallySound (decls : Declarations) :
    (system decls).LocallySound (fun model : Model decls => ClauseHolds (valuation model)) :=
  Proofs.Logic.Consequence.Resolution.RigidEquality.locallySound decls

/-- Checked replay proves standard UNSAT over the fixed declaration signature. -/
theorem finish_unsat {decls : Declarations} {assertions : List SE}
    {lines : List (Line Rule Clause)} (checked : finish decls assertions lines = true) :
    Refutation.Unsat (Holds (decls := decls)) assertions :=
  Proofs.Logic.Consequence.Resolution.RigidEquality.finish_unsat checked

/-- Replay as a checker for the standard verification-reduction API. -/
@[expose] def checker (decls : Declarations) :
    Logic.SoundChecker (Refutation.Unsat (Holds (decls := decls))) (fun _ => List (Line Rule Clause)) :=
  ⟨finish decls, finish_unsat⟩

end Silmaril.Consequence.Resolution.RigidEquality
