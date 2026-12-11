module

public import Silmaril.Computability.Pds.Encode.Defs
public import Silmaril.Computability.MeasuredFamily.Defs
import Silmaril.Proofs.Computability.Pds.Encode

public section

namespace Silmaril.Computability.Pds.Encode

open Silmaril.Computability.Pushdown
open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Saturation
open Silmaril.Computability.Pds.Solver
open Silmaril.Computability.Pds.Cost

universe u

variable {α : Type u}

/-! ## Roundtrip, and the format's unambiguity -/

theorem length_encNat (n : Nat) : (encNat n).length = n + 1 :=
  Proofs.Computability.Pds.Encode.length_encNat n

theorem length_encListWith (f : α → List Tok) (l : List α) :
    (encListWith f l).length = l.length + 1 + (l.map fun a => (f a).length).sum :=
  Proofs.Computability.Pds.Encode.length_encListWith f l

/-- **Roundtrip**: the decoder recovers what the encoder wrote. -/
theorem decQuery_encQuery (q : Query) : decQuery (encQuery q) = some q :=
  Proofs.Computability.Pds.Encode.decQuery_encQuery q

/-- **The parse determines the string.** A token list the decoder accepts *is* the encoding
of the query it returns, so the format is unambiguous and the length of an accepted string
is the encoded length of its query. -/
theorem decQuery_sound (ts : List Tok) (q : Query) (h : decQuery ts = some q) :
    ts = encQuery q :=
  Proofs.Computability.Pds.Encode.decQuery_sound ts q h

theorem encQuery_injective {q q' : Query} (h : encQuery q = encQuery q') : q = q' :=
  Proofs.Computability.Pds.Encode.encQuery_injective h

/-! ## Every size parameter is bounded by the encoded length

This is what the unary encoding is for: no short string can ask for many ambient states, so
a bound that is exponential in the state count is still single-exponential in the input
length. -/

/-- **The size parameter is at most the encoded length.** -/
theorem size_le_length (q : Query) : q.size ≤ (encQuery q).length :=
  Proofs.Computability.Pds.Encode.size_le_length q

theorem states_length_le_length (q : Query) : q.states.length ≤ (encQuery q).length :=
  Proofs.Computability.Pds.Encode.states_length_le_length q

theorem letters_length_le_length (q : Query) : q.letters.length ≤ (encQuery q).length :=
  Proofs.Computability.Pds.Encode.letters_length_le_length q

/-- The fuel the solver is run at — the one the early-stop loop provably never exhausts — is
itself bounded by a single exponential in the encoded length. -/
theorem fuel_le {q : Query} {n : Nat} (hs : q.states.length ≤ n)
    (hl : q.letters.length ≤ n) : q.fuel ≤ 2 ^ (3 * n) + 1 :=
  Proofs.Computability.Pds.Encode.fuel_le hs hl

/-! ## Well-formedness gives the solver's hypotheses

Each check is a scan. The candidate-edge hypothesis is **not** checked by enumerating the
candidate universe — that is exponential — but by requiring each edge's obligation list to
be already canonical, which implies it is a sublist of the state list. -/

theorem wellFormed_nodup {q : Query} (h : q.wellFormed = true) : q.automaton.edges.Nodup :=
  Proofs.Computability.Pds.Encode.wellFormed_nodup h

theorem wellFormed_cand {q : Query} (h : q.wellFormed = true) :
    ∀ e ∈ q.automaton.edges, e ∈ candidateEdges q.states q.letters :=
  Proofs.Computability.Pds.Encode.wellFormed_cand h

theorem wellFormed_source {q : Query} (h : q.wellFormed = true) :
    ∀ r ∈ q.system.rules, (Sum.inl r.source : Nat ⊕ Nat) ∈ q.states :=
  Proofs.Computability.Pds.Encode.wellFormed_source h

theorem wellFormed_pop {q : Query} (h : q.wellFormed = true) :
    ∀ r ∈ q.system.rules, r.pop ∈ q.letters :=
  Proofs.Computability.Pds.Encode.wellFormed_pop h

/-! ## Behaviour on invalid strings

A string that does not decode, or decodes to a query that fails the structural checks, is
answered `false` and costs nothing: the solver is not run. **That is a convention**, not a
claim about any language's hardness. -/

theorem decideEncodedWith_eq_false_of_none {cmp : Nat} {ts : List Tok}
    (h : decQuery ts = none) : decideEncodedWith cmp ts = false :=
  Proofs.Computability.Pds.Encode.decideEncodedWith_eq_false_of_none h

theorem decideEncoded_eq_false_of_none {ts : List Tok} (h : decQuery ts = none) :
    decideEncoded ts = false :=
  Proofs.Computability.Pds.Encode.decideEncodedWith_eq_false_of_none h

theorem decideEncodedWith_eq_false_of_not_wellFormed {cmp : Nat} {ts : List Tok} {q : Query}
    (h : decQuery ts = some q) (hwf : q.wellFormed = false) :
    decideEncodedWith cmp ts = false :=
  Proofs.Computability.Pds.Encode.decideEncodedWith_eq_false_of_not_wellFormed h hwf

theorem decideEncoded_eq_false_of_not_wellFormed {ts : List Tok} {q : Query}
    (h : decQuery ts = some q) (hwf : q.wellFormed = false) : decideEncoded ts = false :=
  Proofs.Computability.Pds.Encode.decideEncodedWith_eq_false_of_not_wellFormed h hwf

theorem encodedCharge_eq_zero_of_none {cmp : Nat} {ts : List Tok}
    (h : decQuery ts = none) : encodedCharge cmp ts = 0 :=
  Proofs.Computability.Pds.Encode.encodedCharge_eq_zero_of_none h

/-- **On a well-formed encoding the answer is the fast solver's own decision**: the
tabulated acceptance check on the automaton the early-stop loop returns. Composing this with
`Solver.reaches_iff_acceptsCheckDp_fix_dom` turns it into a reachability statement — under
that theorem's denotation hypotheses, which this format does **not** check. -/
theorem decideEncodedWith_encQuery {cmp : Nat} {q : Query} (hwf : q.wellFormed = true) :
    decideEncodedWith cmp (encQuery q)
      = acceptsCheckDp q.states (saturateFix q.states q.system q.automaton q.fuel)
          q.queryState q.stack :=
  Proofs.Computability.Pds.Encode.decideEncodedWith_encQuery hwf

/-! ## The charge, in the encoded length -/

/-- **The charge of the solver core on a decoded query**, single-exponential in the encoded
length. The decoder's own work is **not** included. -/
theorem decideQuery_cost_le (cmp : Nat) (q : Query) (hwf : q.wellFormed = true) :
    (decideQuery cmp q).cost ≤ 2 ^ (188 * (encQuery q).length + 188) * (cmp + 1) :=
  Proofs.Computability.Pds.Encode.decideQuery_cost_le cmp q hwf

/-- **The charge of the decision, for every input string**, with no hypotheses: an invalid
string costs nothing, and a valid one costs at most a single exponential in its length. -/
theorem encodedCharge_le (cmp : Nat) (ts : List Tok) :
    encodedCharge cmp ts ≤ 2 ^ (188 * ts.length + 188) * (cmp + 1) :=
  Proofs.Computability.Pds.Encode.encodedCharge_le cmp ts

/-- **With each index comparison charged its own unary length.** An index of the input is
written in unary, hence is at most the input length, so charging `cmp := |ts|` for comparing
two of them is defensible — and the bound stays single-exponential in the input length, with
no hypotheses at all. -/
theorem encodedCharge_indexCharge_le (ts : List Tok) :
    encodedCharge ts.length ts ≤ 2 ^ (189 * ts.length + 189) :=
  Proofs.Computability.Pds.Encode.encodedCharge_indexCharge_le ts

/-! ## The shape of the bound, against this repository's clock budgets

`Silmaril.Computability.PolynomialClock.exponentialBudget` is `2 ^ (c · (n + 1) ^ d)`, which
at the linear clock `⟨c, 1⟩` is exactly `2 ^ (c · n + c)` — the shape of the bounds above.
These are **arithmetic identities only**: there is no `Program` and no `HasTimeDecider` here,
so they are not `Complexity.EXPTIME` statements. What a membership claim would still need is
surveyed in
[docs/projects/computability/pds-encoded-input.md](../../../../docs/projects/computability/pds-encoded-input.md). -/

theorem chargeClock_exponentialBudget (n : Nat) :
    Silmaril.Computability.PolynomialClock.exponentialBudget chargeClock n
      = 2 ^ (188 * n + 188) :=
  Proofs.Computability.Pds.Encode.chargeClock_exponentialBudget n

theorem encodedCharge_le_exponentialBudget (cmp : Nat) (ts : List Tok) :
    encodedCharge cmp ts
      ≤ Silmaril.Computability.PolynomialClock.exponentialBudget chargeClock ts.length
          * (cmp + 1) :=
  Proofs.Computability.Pds.Encode.encodedCharge_le_exponentialBudget cmp ts

theorem encodedCharge_indexCharge_le_exponentialBudget (ts : List Tok) :
    encodedCharge ts.length ts
      ≤ Silmaril.Computability.PolynomialClock.exponentialBudget indexChargeClock
          ts.length :=
  Proofs.Computability.Pds.Encode.encodedCharge_indexCharge_le_exponentialBudget ts

/-! ## The front end, as far as it goes -/

section FrontEnd

variable {Q T Γ : Type}

/-- **The solver's state count is linear in the word length** for a fixed machine: one
auxiliary state, and one root per control state per position. This is a bound on the
compiled instance's *syntax*; the time to compile it is charged nowhere. The syntax size of
the compiled *system* is the outstanding front-end lemma — see the docs. -/
theorem length_solverStates (m : Alternating.Machine Q T Γ) (w : List T) :
    (Bridge.solverStates m w).length = 1 + m.controlStates.length * (w.length + 1) :=
  Proofs.Computability.Pds.Encode.length_solverStates m w

end FrontEnd

end Silmaril.Computability.Pds.Encode
