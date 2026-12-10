module

public import Silmaril.Computability.Pds.Checker.Defs
import Silmaril.Proofs.Computability.Pds.Checker

public section

namespace Silmaril.Computability.Pds.Checker

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Saturation
open Silmaril.Computability.Pds.Solver
open Silmaril.Computability.Pds.Cost
open Silmaril.Computability.Pds.Encode

universe u

variable {α : Type u}

/-! ## Erasure: the charged decoder decodes, the charged validator validates -/

theorem decNatC_value (ts : List Tok) : (decNatC ts).value = decNat ts :=
  Proofs.Computability.Pds.Checker.decNatC_value ts

theorem decStateC_value (ts : List Tok) : (decStateC ts).value = decState ts :=
  Proofs.Computability.Pds.Checker.decStateC_value ts

theorem decListWithC_value {d : List Tok → Charged (Option (α × List Tok))}
    {dv : List Tok → Option (α × List Tok)} (h : ∀ ts, (d ts).value = dv ts)
    (ts : List Tok) : (decListWithC d ts).value = decListWith dv ts :=
  Proofs.Computability.Pds.Checker.decListWithC_value h ts

/-- **The charged decoder decodes**: its value is the uncharged decoder of
[the encoded topic](../Encode/Defs.lean). -/
theorem decQueryC_value (ts : List Tok) : (decQueryC ts).value = decQuery ts :=
  Proofs.Computability.Pds.Checker.decQueryC_value ts

/-- **The charged validator validates.** -/
theorem validC_value (cmp : Nat) (q : Query) : (validC cmp q).value = valid q :=
  Proofs.Computability.Pds.Checker.validC_value cmp q

theorem validC_cost (cmp : Nat) (q : Query) : (validC cmp q).cost = validCost cmp q :=
  Proofs.Computability.Pds.Checker.validC_cost cmp q

/-- Each charged check computes the corresponding conjunct of `valid`, which is what makes
the early rejection in `validCost` the spec's own. -/
theorem nodupEdgesC_value (cmp : Nat) (es : List (Edge (Nat ⊕ Nat) Nat)) :
    (nodupEdgesC cmp es).value = decide es.Nodup :=
  Proofs.Computability.Pds.Checker.nodupEdgesC_value cmp es

theorem edgeChecksC_value (cmp : Nat) (states : List (Nat ⊕ Nat)) (letters : List Nat)
    (e : Edge (Nat ⊕ Nat) Nat) :
    (edgeChecksC cmp states letters e).value = edgeOk states letters e :=
  Proofs.Computability.Pds.Checker.edgeChecksC_value cmp states letters e

theorem ruleChecksC_value (cmp : Nat) (states : List (Nat ⊕ Nat)) (letters : List Nat)
    (r : Rule Nat Nat) :
    (ruleChecksC cmp states letters r).value = ruleOk states letters r :=
  Proofs.Computability.Pds.Checker.ruleChecksC_value cmp states letters r

/-! ## The charge of decoding

One unit per token examined, and a fixed power of the token length for **every** input: a
success, a truncated unary prefix, a length field that overshoots, or a nested list that
runs out of tokens. Two facts do the work: a unary length field is itself unary, so the
count it yields is below the input length; and a decoder's remainder is a suffix of its
input. -/

theorem decNatC_cost_le (ts : List Tok) : (decNatC ts).cost ≤ ts.length + 1 :=
  Proofs.Computability.Pds.Checker.decNatC_cost_le ts

theorem decCountC_cost {d : List Tok → Charged (Option (α × List Tok))} {k : Nat}
    (hd : ∀ ts : List Tok, (d ts).cost ≤ (ts.length + 2) ^ k)
    (hrest : ∀ (ts : List Tok) (a : α) (rest : List Tok),
      (d ts).value = some (a, rest) → rest.length ≤ ts.length) (n : Nat) (ts : List Tok) :
    (decCountC d n ts).cost ≤ (n + 1) * ((ts.length + 2) ^ k + 1) :=
  Proofs.Computability.Pds.Checker.decCountC_cost hd hrest n ts

theorem decListWithC_cost {d : List Tok → Charged (Option (α × List Tok))}
    {dv : List Tok → Option (α × List Tok)} {k : Nat}
    (herase : ∀ ts, (d ts).value = dv ts)
    (hd : ∀ ts : List Tok, (d ts).cost ≤ (ts.length + 2) ^ k)
    (hrest : ∀ (ts : List Tok) (a : α) (rest : List Tok),
      (d ts).value = some (a, rest) → rest.length ≤ ts.length) (ts : List Tok) :
    (decListWithC d ts).cost ≤ (ts.length + 2) ^ (k + 3) :=
  Proofs.Computability.Pds.Checker.decListWithC_cost herase hd hrest ts

/-- **Decoding a whole query is polynomial in the token length**, on every input. -/
theorem decQueryC_cost (ts : List Tok) : (decQueryC ts).cost ≤ (ts.length + 2) ^ 16 :=
  Proofs.Computability.Pds.Checker.decQueryC_cost ts

/-! ## The charge of validating

The scans and the **rebuilds** — each edge's canonical obligation list is recomputed with
`Cost.canonC` and compared — with early rejection, and never an enumeration of
`Saturation.candidateEdges`. -/

/-- **Validating is polynomial in the query's size parameter**, which
[the encoded topic](../Encode/Thms.lean) bounds by the encoded length. -/
theorem validCost_le (cmp : Nat) (q : Query) :
    validCost cmp q ≤ (q.size + 2) ^ 15 * (cmp + 1) :=
  Proofs.Computability.Pds.Checker.validCost_le cmp q

/-- **Decoding and validating together are polynomial in the token length.** Only the
solver core is exponential. -/
theorem decode_validate_poly (cmp : Nat) (ts : List Tok) {q : Query}
    (hd : decQuery ts = some q) :
    (decQueryC ts).cost + validCost cmp q
      ≤ (ts.length + 2) ^ 16 + (ts.length + 2) ^ 15 * (cmp + 1) :=
  Proofs.Computability.Pds.Checker.decode_validate_poly cmp ts hd

/-! ## Validity

`valid` is strictly stronger than `Encode.Query.wellFormed`: it adds the side conditions the
solver's `iff` needs. The two are separate definitions, and
[the encoded topic's](../Encode/Defs.lean) `decideEncoded` keeps its own, weaker meaning. -/

theorem valid_wellFormed {q : Query} (h : valid q = true) : Query.wellFormed q = true :=
  Proofs.Computability.Pds.Checker.valid_wellFormed h

theorem valid_nodup {q : Query} (h : valid q = true) : q.automaton.edges.Nodup :=
  Proofs.Computability.Pds.Checker.valid_nodup h

theorem valid_cand {q : Query} (h : valid q = true) :
    ∀ e ∈ q.automaton.edges, e ∈ candidateEdges q.states q.letters :=
  Proofs.Computability.Pds.Checker.valid_cand h

/-- **No edge obligation is a control root**, which is the standard requirement of the
saturation construction and what the solver's soundness needs. -/
theorem valid_noRootTargets {q : Query} (h : valid q = true) : NoRootTargets q.automaton :=
  Proofs.Computability.Pds.Checker.valid_noRootTargets h

theorem valid_final {q : Query} (h : valid q = true) :
    ∀ x ∈ q.automaton.final, x ∈ q.states :=
  Proofs.Computability.Pds.Checker.valid_final h

theorem valid_rule {q : Query} (h : valid q = true) :
    ∀ r ∈ q.system.rules, ((Sum.inl r.source : Nat ⊕ Nat) ∈ q.states ∧ r.pop ∈ q.letters) ∧
      ∀ tg ∈ r.targets, (Sum.inl tg.location : Nat ⊕ Nat) ∈ q.states :=
  Proofs.Computability.Pds.Checker.valid_rule h

theorem valid_queryState {q : Query} (h : valid q = true) :
    q.queryState = Sum.inl (queryLoc q) :=
  Proofs.Computability.Pds.Checker.valid_queryState h

/-! ## The accepted strings are a reachability language -/

/-- **On a valid query the solver decides reachability.** The target set is the automaton's
own `Saturation.configSet`, which makes the solver's denotation hypotheses hold by
definition; validity supplies all the others, and the fuel is the one the early-stop loop
provably never exhausts. -/
theorem valid_reach_iff {q : Query} (hv : valid q = true) :
    acceptsCheckDp q.states (saturateFix q.states q.system q.automaton q.fuel)
        q.queryState q.stack = true ↔
      q.system.Reaches (configSet q.automaton) (queryConfig q) :=
  Proofs.Computability.Pds.Checker.valid_reach_iff hv

/-- **The checker accepts exactly the valid encodings of true reachability instances.**
A string that is not an encoding, or encodes a query failing validation, is rejected. -/
theorem decideEncodedReach_eq_true_iff (ts : List Tok) :
    decideEncodedReach ts = true ↔
      ∃ q : Query, decQuery ts = some q ∧ valid q = true ∧
        q.system.Reaches (configSet q.automaton) (queryConfig q) :=
  Proofs.Computability.Pds.Checker.decideEncodedReach_eq_true_iff ts

/-! ## The whole charge -/

/-- **The checker's total charge**, for every input string: decoding, validation and the
solver core, single-exponential in the token length. The fuel arithmetic itself — building
the numeral `Solver.fixFuel`, which multiplies `2 ^ |states|` — is **not** charged, nor is
the `Cost.Charged` bookkeeping; see
[docs/projects/computability/pds-encoded-checker.md](../../../../docs/projects/computability/pds-encoded-checker.md).
**No `Complexity.EXPTIME` membership is claimed.** -/
theorem encodedChargeTotal_le (cmp : Nat) (ts : List Tok) :
    encodedChargeTotal cmp ts ≤ 2 ^ (188 * ts.length + 190) * (cmp + 1) :=
  Proofs.Computability.Pds.Checker.encodedChargeTotal_le cmp ts

end Silmaril.Computability.Pds.Checker
