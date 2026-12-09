module

public import Silmaril.Computability.Pds.Cost.Defs
public import Silmaril.Computability.Pds.Bridge.Thms
import Silmaril.Proofs.Computability.Pds.Cost

public section

namespace Silmaril.Computability.Pds.Cost

open Silmaril.Computability.Pushdown
open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Saturation
open Silmaril.Computability.Pds.Obligation
open Silmaril.Computability.Pds.Solver

universe u v w

variable {S : Type u} {Γ : Type v} {α : Type w}

@[simp] theorem tick_value (n : Nat) (c : Charged α) : (c.tick n).value = c.value := rfl

@[simp] theorem tick_cost (n : Nat) (c : Charged α) : (c.tick n).cost = c.cost + n := rfl

/-! ## Erasure

Each instrumented function's **value** is the fast solver's own function. This is what makes
the charges below charges of the solver's execution rather than of a separate model. -/

section Erasure

variable [DecidableEq S] [DecidableEq Γ]

omit [DecidableEq Γ] in
theorem memC_value (cmp : Nat) (x : S) (l : List S) :
    (memC cmp x l).value = decide (x ∈ l) :=
  Proofs.Computability.Pds.Cost.memC_value cmp x l

omit [DecidableEq Γ] in
theorem eqListC_value (cmp : Nat) (l m : List S) :
    (eqListC cmp l m).value = decide (l = m) :=
  Proofs.Computability.Pds.Cost.eqListC_value cmp l m

omit [DecidableEq Γ] in
theorem canonC_value (cmp : Nat) (T states : List S) :
    (canonC cmp T states).value = canon states T :=
  Proofs.Computability.Pds.Cost.canonC_value cmp T states

omit [DecidableEq Γ] in
theorem dedupC_value (cmp : Nat) (l : List (List S)) :
    (dedupC cmp l).value = l.dedup :=
  Proofs.Computability.Pds.Cost.dedupC_value cmp l

omit [DecidableEq Γ] in
theorem joinStepC_value (cmp : Nat) (states : List S) (acc opts : List (List S)) :
    (joinStepC cmp states acc opts).value = joinStep states acc opts :=
  Proofs.Computability.Pds.Cost.joinStepC_value cmp states acc opts

omit [DecidableEq Γ] in
/-- The charged fold computes the fold, given a charged evaluator for the options. -/
theorem joinAllC_value (cmp : Nat) (states : List S)
    {optsC : α → Charged (List (List S))} {opts : α → List (List S)}
    (herase : ∀ a, (optsC a).value = opts a) (as : List α) (acc : List (List S)) :
    (joinAllC cmp states optsC as acc).value = joinAll states opts as acc :=
  Proofs.Computability.Pds.Cost.joinAllC_value cmp states herase as acc

omit [DecidableEq Γ] in
theorem tableLookupC_value (cmp : Nat) (q : S) (tab : Table S) :
    (tableLookupC cmp q tab).value = tableLookup tab q :=
  Proofs.Computability.Pds.Cost.tableLookupC_value cmp q tab

theorem leadTableC_value (cmp : Nat) (states : List S) (A : Automaton S Γ) (w : List Γ) :
    (leadTableC cmp states A w).value = leadTable states A w :=
  Proofs.Computability.Pds.Cost.leadTableC_value cmp states A w

theorem leadSetsDpC_value (cmp : Nat) (states : List S) (A : Automaton S Γ) (q : S)
    (w : List Γ) : (leadSetsDpC cmp states A q w).value = leadSetsDp states A q w :=
  Proofs.Computability.Pds.Cost.leadSetsDpC_value cmp states A q w

theorem acceptsCheckDpC_value (cmp : Nat) (states : List S) (A : Automaton S Γ) (q : S)
    (w : List Γ) : (acceptsCheckDpC cmp states A q w).value = acceptsCheckDp states A q w :=
  Proofs.Computability.Pds.Cost.acceptsCheckDpC_value cmp states A q w

end Erasure

section ErasureRound

variable {P : Type u} {X : Type u} [DecidableEq P] [DecidableEq X] [DecidableEq Γ]

theorem satStepDpC_value (cmp : Nat) (states : List (P ⊕ X)) (s : System P Γ)
    (A : Automaton (P ⊕ X) Γ) :
    (satStepDpC cmp states s A).value = satStepDp states s A :=
  Proofs.Computability.Pds.Cost.satStepDpC_value cmp states s A

theorem edgesCoveredC_value (cmp : Nat) (A' A : Automaton (P ⊕ X) Γ) :
    (edgesCoveredC cmp A' A).value = EdgesCovered A' A :=
  Proofs.Computability.Pds.Cost.edgesCoveredC_value cmp A' A

theorem saturateFixC_value (cmp : Nat) (states : List (P ⊕ X)) (s : System P Γ) (n : Nat)
    (A : Automaton (P ⊕ X) Γ) :
    (saturateFixC cmp states s A n).value = saturateFix states s A n :=
  Proofs.Computability.Pds.Cost.saturateFixC_value cmp states s n A

/-- **The charged path computes the fast solver's decision.** -/
theorem solveAndCheckC_value (cmp : Nat) (states : List (P ⊕ X)) (s : System P Γ)
    (A₀ : Automaton (P ⊕ X) Γ) (fuel : Nat) (q : P ⊕ X) (stack : List Γ) :
    (solveAndCheckC cmp states s A₀ fuel q stack).value =
      acceptsCheckDp states (saturateFix states s A₀ fuel) q stack :=
  Proofs.Computability.Pds.Cost.solveAndCheckC_value cmp states s A₀ fuel q stack

end ErasureRound

/-! ## The charges

Every bound has the shape `b ^ k * (cmp + 1)` for a budget `b` that is at least two, at
least the number of ambient states, and at least `2 ^ |states|` — the solver's own bound on
the number of canonical obligation sets. Lengths that can exceed the budget are carried as a
power `b ^ j`. The exponents are **not optimized**; what they say is that the charge is a
fixed power of the budget. -/

section FoldCharge

variable [DecidableEq S] [DecidableEq Γ] {b cmp : Nat}

omit [DecidableEq Γ] in
/-- **One fold step**: the pairwise unions, their canonicalizations, and the deduplication
with its obligation-list equalities. -/
theorem joinStepC_cost (hb : 2 ≤ b) (cmp : Nat) {states : List S}
    (hstates : states.length ≤ b) {acc opts : List (List S)} (hacc : acc.length ≤ b)
    (haccEl : ∀ a ∈ acc, a.length ≤ b) (hopts : opts.length ≤ b)
    (hoptsEl : ∀ o ∈ opts, o.length ≤ b) :
    (joinStepC cmp states acc opts).cost ≤ b ^ 13 * (cmp + 1) :=
  Proofs.Computability.Pds.Cost.joinStepC_cost hb cmp hstates hacc haccEl hopts hoptsEl

/-- **One suffix table of the obligation dynamic program**, including every table lookup,
every edge scan, every canonicalization and every deduplication it performs. -/
theorem leadTableC_cost (hb : 2 ≤ b) (cmp : Nat) {states : List S}
    (hstates : states.length ≤ b) (hsets : 2 ^ states.length ≤ b) {A : Automaton S Γ}
    (hE : A.edges.length ≤ b ^ 3) (hdeg : ∀ e ∈ A.edges, e.targets.length ≤ b)
    {w : List Γ} (hw : w.length ≤ b) :
    (leadTableC cmp states A w).cost ≤ b ^ 31 * (cmp + 1) :=
  Proofs.Computability.Pds.Cost.leadTableC_cost hb cmp hstates hsets hE hdeg hw

/-- **One replacement word's tables**, as a rule's fold rebuilds them per target. -/
theorem leadSetsDpC_cost (hb : 2 ≤ b) (cmp : Nat) {states : List S}
    (hstates : states.length ≤ b) (hsets : 2 ^ states.length ≤ b) {A : Automaton S Γ}
    (hE : A.edges.length ≤ b ^ 3) (hdeg : ∀ e ∈ A.edges, e.targets.length ≤ b) (q : S)
    {w : List Γ} (hw : w.length ≤ b) :
    (leadSetsDpC cmp states A q w).cost ≤ b ^ 32 * (cmp + 1) :=
  Proofs.Computability.Pds.Cost.leadSetsDpC_cost hb cmp hstates hsets hE hdeg q hw

/-- **The final membership question**: one Boolean per state per stack suffix, with every
lookup and every edge scan charged. -/
theorem acceptsCheckDpC_cost (hb : 2 ≤ b) (cmp : Nat) {states : List S}
    (hstates : states.length ≤ b) {A : Automaton S Γ} (hE : A.edges.length ≤ b ^ 3)
    (hdeg : ∀ e ∈ A.edges, e.targets.length ≤ b) (hfinal : A.final.length ≤ b) (q : S)
    {w : List Γ} (hw : w.length ≤ b) :
    (acceptsCheckDpC cmp states A q w).cost ≤ b ^ 18 * (cmp + 1) :=
  Proofs.Computability.Pds.Cost.acceptsCheckDpC_cost hb cmp hstates hE hdeg hfinal q hw

end FoldCharge

section RoundCharge

variable {P : Type u} {X : Type u} [DecidableEq P] [DecidableEq X] [DecidableEq Γ]
variable {b cmp : Nat}

/-- **The charged single-round bound**: one optimized saturation round, including every
rule's replacement-word tables, the construction of the candidate edges, and the union into
the edge set with its edge equalities. -/
theorem satStepDpC_cost (hb : 2 ≤ b) (cmp : Nat) {states : List (P ⊕ X)}
    (hstates : states.length ≤ b) (hsets : 2 ^ states.length ≤ b) {s : System P Γ}
    (hrs : s.rules.length ≤ b) (htargets : ∀ r ∈ s.rules, r.targets.length ≤ b)
    (hpush : ∀ r ∈ s.rules, ∀ tg ∈ r.targets, tg.push.length ≤ b)
    {A : Automaton (P ⊕ X) Γ} (hE : A.edges.length ≤ b ^ 3)
    (hdeg : ∀ e ∈ A.edges, e.targets.length ≤ b) :
    (satStepDpC cmp states s A).cost ≤ b ^ 42 * (cmp + 1) :=
  Proofs.Computability.Pds.Cost.satStepDpC_cost hb cmp hstates hsets hrs htargets hpush hE
    hdeg

/-- **The charge of the whole early-stop loop**, fixed-point tests included. The invariants
the round bound needs — distinct candidate edges, and obligation lists no longer than the
state list — are preserved along the loop, which is what carries the induction. -/
theorem saturateFixC_cost (hb : 2 ≤ b) (cmp : Nat) {states : List (P ⊕ X)}
    (hstates : states.length ≤ b) (hsets : 2 ^ states.length ≤ b) {letters : List Γ}
    (hletters : letters.length ≤ b) {s : System P Γ} (hrs : s.rules.length ≤ b)
    (htargets : ∀ r ∈ s.rules, r.targets.length ≤ b)
    (hpush : ∀ r ∈ s.rules, ∀ tg ∈ r.targets, tg.push.length ≤ b)
    (hsource : ∀ r ∈ s.rules, (Sum.inl r.source : P ⊕ X) ∈ states)
    (hpop : ∀ r ∈ s.rules, r.pop ∈ letters) {A₀ : Automaton (P ⊕ X) Γ}
    (hnodup : A₀.edges.Nodup)
    (hcand : ∀ e ∈ A₀.edges, e ∈ candidateEdges states letters)
    (hdeg : ∀ e ∈ A₀.edges, e.targets.length ≤ b) {fuel : Nat} (hfuel : fuel ≤ b) :
    (saturateFixC cmp states s A₀ fuel).cost ≤ b ^ 46 * (cmp + 1) :=
  Proofs.Computability.Pds.Cost.saturateFixC_cost hb cmp hstates hsets hletters hrs
    htargets hpush hsource hpop hnodup hcand hdeg hfuel

/-- **The charge of the whole optimized solver path.** -/
theorem solveAndCheckC_cost (hb : 2 ≤ b) (cmp : Nat) {states : List (P ⊕ X)}
    (hstates : states.length ≤ b) (hsets : 2 ^ states.length ≤ b) {letters : List Γ}
    (hletters : letters.length ≤ b) {s : System P Γ} (hrs : s.rules.length ≤ b)
    (htargets : ∀ r ∈ s.rules, r.targets.length ≤ b)
    (hpush : ∀ r ∈ s.rules, ∀ tg ∈ r.targets, tg.push.length ≤ b)
    (hsource : ∀ r ∈ s.rules, (Sum.inl r.source : P ⊕ X) ∈ states)
    (hpop : ∀ r ∈ s.rules, r.pop ∈ letters) {A₀ : Automaton (P ⊕ X) Γ}
    (hnodup : A₀.edges.Nodup)
    (hcand : ∀ e ∈ A₀.edges, e ∈ candidateEdges states letters)
    (hdeg : ∀ e ∈ A₀.edges, e.targets.length ≤ b) (hfinal : A₀.final.length ≤ b)
    {fuel : Nat} (hfuel : fuel ≤ b) (q : P ⊕ X) {stack : List Γ}
    (hstack : stack.length ≤ b) :
    (solveAndCheckC cmp states s A₀ fuel q stack).cost ≤ b ^ 47 * (cmp + 1) :=
  Proofs.Computability.Pds.Cost.solveAndCheckC_cost hb cmp hstates hsets hletters hrs
    htargets hpush hsource hpop hnodup hcand hdeg hfinal hfuel q hstack

/-! ### In the size parameter -/

omit [DecidableEq P] [DecidableEq X] [DecidableEq Γ] in
theorem two_le_budget (states : List (P ⊕ X)) (letters : List Γ) (s : System P Γ)
    (A₀ : Automaton (P ⊕ X) Γ) (stack : List Γ) (fuel : Nat) :
    2 ≤ budget states letters s A₀ stack fuel :=
  Proofs.Computability.Pds.Cost.two_le_budget states letters s A₀ stack fuel

omit [DecidableEq P] [DecidableEq X] [DecidableEq Γ] in
theorem size_le_budget (states : List (P ⊕ X)) (letters : List Γ) (s : System P Γ)
    (A₀ : Automaton (P ⊕ X) Γ) (stack : List Γ) (fuel : Nat) :
    size states letters s A₀ stack ≤ budget states letters s A₀ stack fuel :=
  Proofs.Computability.Pds.Cost.size_le_budget states letters s A₀ stack fuel

omit [DecidableEq P] [DecidableEq X] [DecidableEq Γ] in
theorem pow_le_budget (states : List (P ⊕ X)) (letters : List Γ) (s : System P Γ)
    (A₀ : Automaton (P ⊕ X) Γ) (stack : List Γ) (fuel : Nat) :
    2 ^ states.length ≤ budget states letters s A₀ stack fuel :=
  Proofs.Computability.Pds.Cost.pow_le_budget states letters s A₀ stack fuel

/-- **The charge in the size parameter.** -/
theorem solveAndCheckC_cost_budget (cmp : Nat) {states : List (P ⊕ X)} {letters : List Γ}
    {s : System P Γ} {A₀ : Automaton (P ⊕ X) Γ} {stack : List Γ} {fuel : Nat}
    (hletters : letters.length ≤ size states letters s A₀ stack)
    (hsource : ∀ r ∈ s.rules, (Sum.inl r.source : P ⊕ X) ∈ states)
    (hpop : ∀ r ∈ s.rules, r.pop ∈ letters) (hnodup : A₀.edges.Nodup)
    (hcand : ∀ e ∈ A₀.edges, e ∈ candidateEdges states letters) (q : P ⊕ X) :
    (solveAndCheckC cmp states s A₀ fuel q stack).cost
      ≤ budget states letters s A₀ stack fuel ^ 47 * (cmp + 1) :=
  Proofs.Computability.Pds.Cost.solveAndCheckC_cost_budget cmp hletters hsource hpop hnodup
    hcand q

/-- **Single-exponential, spelled out.** A fixed power of the size parameter and the fuel,
times `2 ^ (47 · (|states| + 1))`, times the atom-comparison charge `cmp + 1`. The exponent
is not optimized; `cmp := 1` is the finite-index reading. -/
theorem solveAndCheckC_cost_single_exponential (cmp : Nat) {states : List (P ⊕ X)}
    {letters : List Γ} {s : System P Γ} {A₀ : Automaton (P ⊕ X) Γ} {stack : List Γ}
    {fuel : Nat} (hletters : letters.length ≤ size states letters s A₀ stack)
    (hsource : ∀ r ∈ s.rules, (Sum.inl r.source : P ⊕ X) ∈ states)
    (hpop : ∀ r ∈ s.rules, r.pop ∈ letters) (hnodup : A₀.edges.Nodup)
    (hcand : ∀ e ∈ A₀.edges, e ∈ candidateEdges states letters) (q : P ⊕ X) :
    (solveAndCheckC cmp states s A₀ fuel q stack).cost
      ≤ (size states letters s A₀ stack + fuel + 2) ^ 47
          * 2 ^ (47 * (states.length + 1)) * (cmp + 1) :=
  Proofs.Computability.Pds.Cost.solveAndCheckC_cost_single_exponential cmp hletters hsource
    hpop hnodup hcand q

end RoundCharge

/-! ## On a supplied word

Compiling a machine and a word into the system and the target automaton is **not** charged:
the charged path takes them as inputs and `size` measures them. -/

section BridgeCharge

open Silmaril.Computability.Pds.Bridge

variable {Q T Γ' : Type} [DecidableEq Q] [DecidableEq T] [DecidableEq Γ']

/-- **The charged path computes the bridge's decision** on a supplied word. -/
theorem solveAndCheckC_value_decideAcceptsFast (cmp : Nat)
    (m : Alternating.Machine Q T Γ') (w : List T)
    (A₀ : Automaton ((Q × Nat) ⊕ Unit) Γ') (fuel : Nat) :
    (solveAndCheckC cmp (solverStates m w) (ofMachine m w) A₀ fuel
        (Sum.inl (m.start, 0)) m.initialStack).value
      = decideAcceptsFast m w A₀ fuel :=
  Proofs.Computability.Pds.Cost.solveAndCheckC_value_decideAcceptsFast cmp m w A₀ fuel

/-- **The charge of deciding a supplied word** on the compiled target automaton of any of
the three acceptance modes. -/
theorem decideAcceptsFast_charge (cmp : Nat) (m : Alternating.Machine Q T Γ') (w : List T)
    (letters : List Γ') (nilRoots anyRoots : List (Q × Nat)) (fuel : Nat)
    (hcover : ∀ γ : Γ', γ ∈ letters)
    (hany : ∀ r ∈ anyRoots, (Sum.inl r : (Q × Nat) ⊕ Unit) ∈ solverStates m w)
    (hletters : letters.length ≤ size (solverStates m w) letters (ofMachine m w)
      (targetAutomatonOf letters nilRoots anyRoots) m.initialStack) :
    (solveAndCheckC cmp (solverStates m w) (ofMachine m w)
        (targetAutomatonOf letters nilRoots anyRoots) fuel (Sum.inl (m.start, 0))
        m.initialStack).cost
      ≤ (size (solverStates m w) letters (ofMachine m w)
            (targetAutomatonOf letters nilRoots anyRoots) m.initialStack + fuel + 2) ^ 47
          * 2 ^ (47 * ((solverStates m w).length + 1)) * (cmp + 1) :=
  Proofs.Computability.Pds.Cost.decideAcceptsFast_charge cmp m w letters nilRoots anyRoots
    fuel hcover hany hletters

end BridgeCharge

end Silmaril.Computability.Pds.Cost
