module

public import Silmaril.Logic.Temporal.TLA.Smt.Integer.Defs
public import Silmaril.Logic.Smt.DPLLT.Arith.Thms
public import Silmaril.Logic.Smt.DPLLT.Mixed.Thms
public import Silmaril.Logic.Reduction.Thms
import Silmaril.Proofs.Logic.Temporal.TLA.Smt.Integer

/-! # Typed integer TLA+ obligations: semantic transport and the mixed checker

`eval_int` and `eval_bool` transport every admitted term: under a valuation that gives each
declared constant a value of its sort (`Typed`), the tagged value of the source term is the
UFLIA value of its encoding in `model`. The domain hypotheses of an obligation establish
`Typed` (`typed_of_holds`), so `valid_of_unsat` reads an unsatisfiable encoded problem back as
source validity, for every policy. `reduction` packages this as a `SoundReduction`. Conversely,
a typed valuation whose model satisfies the encoded problem refutes the source obligation
(`not_valid_of_model`; `not_valid_of_assignment` for an assignment the kernel evaluates).

`clausifiedReduction` sends an admitted obligation, with integer lemmas proposed over the
kernel-evaluable direct encoding of its problem, to `Smt.DPLLT.Mixed.Clausified`. Composed with
`Mixed.clausifiedReduction` and checked by `Mixed.checker (Arith.checker leafKey)`, accepted
Farkas or split certificates for the lemmas and an accepted LRAT refutation of the exact
strengthened CNF prove the source obligation (`Input.valid_of_lrat`). No solver verdict is
used.
-/

@[expose] public section

namespace Silmaril.Logic.Temporal.TLA.Smt.Integer

open Resolution DataElab DataElab.Tagged
open Data.Tagged (Value)

universe u

variable {policy : Policy.{u}} {ctx : Context} {v : Valuation Value.{u}}

/-! ## Transport -/

theorem eval_int (typed : Typed ctx v) {t : Term} {e : IntTerm} (h : reifyInt ctx t = some e) :
    eval policy v t = Value.integer ((model ctx v).eval e) :=
  Proofs.Logic.Temporal.TLA.Smt.Integer.eval_int typed t e h

theorem eval_bool (typed : Typed ctx v) {t : Term} {φ : Formula} (h : reifyBool ctx t = some φ) :
    eval policy v t = Value.boolean ((model ctx v).eval φ) :=
  Proofs.Logic.Temporal.TLA.Smt.Integer.eval_bool typed t φ h

theorem holds_iff (typed : Typed ctx v) {t : Term} {φ : Formula} (h : reifyBool ctx t = some φ) :
    Holds policy v t ↔ (model ctx v).Holds φ :=
  Proofs.Logic.Temporal.TLA.Smt.Integer.holds_iff typed h

/-- A satisfied domain hypothesis gives its constant a value of the declared sort. -/
theorem has_of_domain {t : Term} {p : BindingId × Kind} (h : domain? t = some p)
    (holds : Holds policy v t) : p.2.Has (v.rigid p.1) :=
  Proofs.Logic.Temporal.TLA.Smt.Integer.has_of_domain h holds

theorem typed_of_holds {hs : List Term} (holds : ∀ t ∈ hs, Holds policy v t) :
    Typed (context hs) v :=
  Proofs.Logic.Temporal.TLA.Smt.Integer.typed_of_holds holds

/-- An unsatisfiable encoded problem proves the source obligation in every policy. -/
theorem valid_of_unsat {o : Obligation} {p : Problem} (encoded : encode o = .ok p)
    (refutes : p.assertions.Unsat) (policy : Policy.{u}) : o.Valid policy :=
  Proofs.Logic.Temporal.TLA.Smt.Integer.valid_of_unsat encoded refutes policy

/-- A countervaluation, the converse direction of `valid_of_unsat` for one model: a valuation
that gives each declared constant a value of its sort and whose model satisfies every encoded
assertion (the encoded hypotheses and the negated goal) refutes the source obligation. -/
theorem not_valid_of_model {o : Obligation} {p : Problem} (encoded : encode o = .ok p)
    (typed : Typed p.context v) (sat : ∀ φ ∈ p.assertions, (model p.context v).Holds φ) :
    ¬ o.Valid policy :=
  Proofs.Logic.Temporal.TLA.Smt.Integer.not_valid_of_model encoded typed sat

/-- A countervaluation given as an assignment (`assignmentValuation`), where no constant is
declared at both sorts: if the assignment's model (`assignmentModel`, which the kernel
evaluates) satisfies every encoded assertion, the source obligation is refuted. -/
theorem not_valid_of_assignment {o : Obligation} {p : Problem} (encoded : encode o = .ok p)
    {ints : BindingId → Int} {bools : BindingId → Bool}
    (sorted : ∀ q ∈ p.context, q.2 = .bool → (q.1, Kind.int) ∉ p.context)
    (sat : ∀ φ ∈ p.assertions, (assignmentModel p.context ints bools).Holds φ) :
    ¬ o.Valid policy :=
  Proofs.Logic.Temporal.TLA.Smt.Integer.not_valid_of_assignment encoded sorted sat

/-- Each admitted obligation emits its typed UFLIA problem. -/
def reduction (policy : Policy.{u}) :
    SoundReduction (fun a : Admitted => a.obligation.Valid policy)
      (Silmaril.Logic.Smt.Uflia.Problem.Unsat (A := signature)) :=
  .ofFunction (fun a => a.problem.assertions) fun a h => valid_of_unsat a.encoded h policy

/-! ## Symbols, atoms and arithmetic leaves -/

theorem symbol_same_sound {n inputs output n' inputs' output'}
    {f : Symbol n inputs output} {g : Symbol n' inputs' output'}
    (h : (f.code == g.code) = true) :
    n = n' ∧ inputs ≍ inputs' ∧ output = output' ∧ f ≍ g :=
  Proofs.Logic.Temporal.TLA.Smt.Integer.symbol_same_sound h

/-- Symbols are equal when their context positions and sorts are. -/
def symbolTest : Silmaril.Logic.Smt.Uflia.SymbolTest signature :=
  ⟨fun f g => Symbol.code f == Symbol.code g, symbol_same_sound⟩

/-- Structural identity of atoms, so each constant and comparison is one skeleton variable. -/
def atomTest : Smt.DPLLT.Clausification.AtomTest signature := .structural symbolTest

/-- Integer constants are arithmetic variables named by their context position. -/
theorem key_injective {p q : IntTerm} {j : Nat} (hp : key p = some j) (hq : key q = some j) :
    p = q :=
  Proofs.Logic.Temporal.TLA.Smt.Integer.key_injective hp hq

def leafKey : Smt.DPLLT.Arith.LeafKey signature := ⟨key, key_injective⟩

/-! ## The mixed checker -/

/-- The kernel-evaluable direct encoding of an admitted problem. -/
abbrev Admitted.encoding (a : Admitted) : Smt.DPLLT.Clausification.Direct.Encoding signature :=
  Smt.DPLLT.Clausification.Direct.encode (some atomTest) a.problem.assertions

/-- An admitted obligation and the integer lemmas proposed over its atom table. -/
structure Input where
  admitted : Admitted
  lemmas : Silmaril.Logic.Smt.DPLLT.Problem admitted.encoding.atoms

def Input.clausified (p : Input) : Smt.DPLLT.Mixed.Clausified signature :=
  .direct (some atomTest) p.admitted.problem.assertions p.lemmas

/-- The strengthened CNF that the LRAT refutation must refute. -/
abbrev Input.cnf (p : Input) : Silmaril.Logic.SAT.CNF := p.clausified.strengthened

/-- Each input emits its faithful clausified problem. -/
def clausifiedReduction (policy : Policy.{u}) :
    SoundReduction (fun p : Input => p.admitted.obligation.Valid policy)
      (Smt.DPLLT.Mixed.Clausified.Unsat (A := signature)) :=
  .ofFunction Input.clausified fun p h => valid_of_unsat p.admitted.encoded h policy

/-- Source validity from theory lemmas and a propositional refutation. -/
def mixedReduction (policy : Policy.{u}) :
    SoundReduction (fun p : Input => p.admitted.obligation.Valid policy)
      (Smt.DPLLT.Mixed.Obligation.Valid (A := signature)) :=
  (clausifiedReduction policy).comp Smt.DPLLT.Mixed.clausifiedReduction

/-- Accepted integer certificates for every lemma and an accepted LRAT refutation of the
exact strengthened CNF prove the source obligation, in every policy. -/
theorem Input.valid_of_lrat (p : Input)
    (accepted : ∀ C ∈ p.lemmas, ∃ c, Smt.DPLLT.Arith.checkClause leafKey _ C c = true)
    (proof : List Silmaril.Logic.SAT.LRAT.Step)
    (refutes : Silmaril.Logic.SAT.LRAT.check p.cnf proof = true) (policy : Policy.{u}) :
    p.admitted.obligation.Valid policy :=
  (mixedReduction policy).certifyChecked
    (Smt.DPLLT.Mixed.checker (Smt.DPLLT.Arith.checker leafKey)) <| by
    rintro r ⟨q, rfl, hr⟩
    exact Smt.DPLLT.Mixed.checked_emit (Smt.DPLLT.Arith.checker leafKey) accepted proof refutes r hr

end Silmaril.Logic.Temporal.TLA.Smt.Integer
