module

public import Silmaril.Computability.Pds.Obligation.Defs
import Silmaril.Proofs.Computability.Pds.Obligation

public section

namespace Silmaril.Computability.Pds.Obligation

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Saturation

universe u v w

variable {S : Type u} {Γ : Type v} {α : Type w}

section Canon

variable [DecidableEq S]

/-! ## Canonical obligation sets

`canon states` is a `List.filter` over the state list, so two obligation sets with the same
members inside `states` canonicalize to the **literally same** list. That is why the fold
may canonicalize at every step without changing its result. -/

theorem canon_eq_of_mem_iff {states l m : List S}
    (h : ∀ x ∈ states, (x ∈ l ↔ x ∈ m)) : canon states l = canon states m :=
  Proofs.Computability.Pds.Obligation.canon_eq_of_mem_iff h

theorem canon_idem (states l : List S) : canon states (canon states l) = canon states l :=
  Proofs.Computability.Pds.Obligation.canon_idem states l

theorem canon_append_canon_left (states l m : List S) :
    canon states (canon states l ++ m) = canon states (l ++ m) :=
  Proofs.Computability.Pds.Obligation.canon_append_canon_left states l m

theorem canon_nil (states : List S) : canon states ([] : List S) = [] :=
  Proofs.Computability.Pds.Obligation.canon_nil states

/-! ## Tables -/

theorem tableLookup_map {states : List S} {f : S → List (List S)} {q : S}
    (hq : q ∈ states) : tableLookup (states.map fun x => (x, f x)) q = f q :=
  Proofs.Computability.Pds.Obligation.tableLookup_map hq

theorem tableLookup_eq_nil_of_not_mem {states : List S} {f : S → List (List S)} {q : S}
    (hq : q ∉ states) : tableLookup (states.map fun x => (x, f x)) q = [] :=
  Proofs.Computability.Pds.Obligation.tableLookup_eq_nil_of_not_mem hq

/-! ## The incremental fold -/

theorem mem_joinStep_iff {states : List S} {acc opts : List (List S)} {T : List S} :
    T ∈ joinStep states acc opts ↔
      ∃ a ∈ acc, ∃ o ∈ opts, T = canon states (a ++ o) :=
  Proofs.Computability.Pds.Obligation.mem_joinStep_iff

/-- **The master fold lemma.** Folding a list of items, each contributing the
canonicalizations of an abstract relation's values, yields exactly the canonicalizations of
the pointwise unions — with no Cartesian product over the items. Stated for an arbitrary
index type, so the per-suffix table and the optimized saturation round share it. -/
theorem mem_joinAll_iff {states : List S} {opts : α → List (List S)}
    {R : α → List S → Prop} (as : List α) (acc : List (List S))
    (hopts : ∀ a ∈ as, ∀ T, T ∈ opts a ↔ ∃ T', R a T' ∧ T = canon states T')
    (hcanon : ∀ a ∈ acc, a = canon states a) (T : List S) :
    T ∈ joinAll states opts as acc ↔
      ∃ a0 ∈ acc, ∃ parts, List.Forall₂ R as parts ∧
        T = canon states (a0 ++ parts.flatten) :=
  Proofs.Computability.Pds.Obligation.mem_joinAll_iff as acc hopts hcanon T

/-! ## Cardinality

Every accumulator and every table entry is a deduplicated list of canonical subsets of the
state list, so none has more than `2 ^ |states|` elements. This is the bound the fold's
step-by-step deduplication buys: without it the accumulator would be bounded only by the
product of the per-item counts. -/

/-- **The cardinality bound.** -/
theorem length_le_two_pow {states : List S} {l : List (List S)} (hnodup : l.Nodup)
    (hcanon : ∀ T ∈ l, T = canon states T) : l.length ≤ 2 ^ states.length :=
  Proofs.Computability.Pds.Obligation.length_le_two_pow hnodup hcanon

/-- **Each intermediate fold step stays within the bound.** -/
theorem joinStep_length_le {states : List S} {acc opts : List (List S)} :
    (joinStep states acc opts).length ≤ 2 ^ states.length :=
  Proofs.Computability.Pds.Obligation.joinStep_length_le

theorem joinStep_nodup {states : List S} {acc opts : List (List S)} :
    (joinStep states acc opts).Nodup :=
  Proofs.Computability.Pds.Obligation.joinStep_nodup

theorem joinAll_nodup_length_le {states : List S} {opts : α → List (List S)}
    (as : List α) (acc : List (List S)) (hnodup : acc.Nodup)
    (hcanon : ∀ a ∈ acc, a = canon states a) (hlen : acc.length ≤ 2 ^ states.length) :
    (joinAll states opts as acc).Nodup ∧
      (joinAll states opts as acc).length ≤ 2 ^ states.length :=
  Proofs.Computability.Pds.Obligation.joinAll_nodup_length_le as acc hnodup hcanon hlen

end Canon

/-! ## The dynamic program -/

section Dp

variable [DecidableEq S] [DecidableEq Γ]

theorem mem_edgesFrom_iff {A : Automaton S Γ} {q : S} {γ : Γ} {e : Edge S Γ} :
    e ∈ edgesFrom A q γ ↔ e ∈ A.edges ∧ e.source = q ∧ e.letter = γ :=
  Proofs.Computability.Pds.Obligation.mem_edgesFrom_iff

theorem leadSetsDp_eq_nil_of_not_mem {states : List S} {A : Automaton S Γ} {q : S}
    (hq : q ∉ states) (w : List Γ) : leadSetsDp states A q w = [] :=
  Proofs.Computability.Pds.Obligation.leadSetsDp_eq_nil_of_not_mem hq w

theorem leadSetsDp_canonical {states : List S} {A : Automaton S Γ} (w : List Γ) (q : S) :
    ∀ T ∈ leadSetsDp states A q w, T = canon states T :=
  Proofs.Computability.Pds.Obligation.leadSetsDp_canonical w q

theorem leadSetsDp_nodup {states : List S} {A : Automaton S Γ} (w : List Γ) (q : S) :
    (leadSetsDp states A q w).Nodup :=
  Proofs.Computability.Pds.Obligation.leadSetsDp_nodup w q

/-- **Every table entry has at most `2 ^ |states|` elements.** -/
theorem leadSetsDp_length_le {states : List S} {A : Automaton S Γ} (w : List Γ) (q : S) :
    (leadSetsDp states A q w).length ≤ 2 ^ states.length :=
  Proofs.Computability.Pds.Obligation.leadSetsDp_length_le w q

/-- **The dynamic program computes exactly `Automaton.Leads`**, up to the canonicalization
of the obligation set — the same equality `Saturation.satCandidates` already works with,
since it canonicalizes its obligation sets too. The hypothesis is the standing invariant
that every edge's obligations lie in the state list. -/
theorem mem_leadSetsDp_iff {states : List S} {A : Automaton S Γ}
    (hstates : ∀ e ∈ A.edges, ∀ q ∈ e.targets, q ∈ states) (w : List Γ) (q : S)
    (hq : q ∈ states) (T : List S) :
    T ∈ leadSetsDp states A q w ↔ ∃ T', A.Leads q w T' ∧ T = canon states T' :=
  Proofs.Computability.Pds.Obligation.mem_leadSetsDp_iff hstates w q hq T

/-! ## The cost recurrence, bounded

Closed forms for the cost **definitions**: `joinStepCost` charges one join per pair and one
comparison per pair of results for the deduplication, and the layer and table costs sum
those. These are counts of a defined abstract operation. **No machine model charges them and
no complexity-class claim follows**; see
[docs/projects/computability/pds-obligation-table.md](../../../../docs/projects/computability/pds-obligation-table.md). -/

omit [DecidableEq Γ] in
/-- **The fold's cost, in closed form**: one bounded step per item, because the accumulator
cannot grow past the cardinality bound. -/
theorem joinAllCost_le {states : List S} {opts : α → List (List S)} {N : Nat}
    (hN : 2 ^ states.length ≤ N) (hopts : ∀ a, (opts a).length ≤ N) (as : List α)
    (acc : List (List S)) (hacc : acc.length ≤ N) :
    joinAllCost states opts as acc ≤ as.length * stepBound N :=
  Proofs.Computability.Pds.Obligation.joinAllCost_le hN hopts as acc hacc

theorem layer_entry_length_le {states : List S} {A : Automaton S Γ} {tab : Table S}
    {γ : Γ} (q : S) :
    (tableLookup (layer states A tab γ) q).length ≤ 2 ^ states.length :=
  Proofs.Computability.Pds.Obligation.layer_entry_length_le q

/-- **One layer's cost, in closed form.** -/
theorem layerCost_le {states : List S} {A : Automaton S Γ} {tab : Table S} {γ : Γ}
    {N D : Nat} (hN : 2 ^ states.length ≤ N)
    (htab : ∀ q, (tableLookup tab q).length ≤ N)
    (hdeg : ∀ e ∈ A.edges, e.targets.length ≤ D) :
    layerCost states A tab γ ≤
      states.length * (A.edges.length * (D * stepBound N) + N * N) :=
  Proofs.Computability.Pds.Obligation.layerCost_le hN htab hdeg

/-- **The whole dynamic program's cost, in closed form**: one bounded layer per letter. With
`N = 2 ^ |states|` and `D` a bound on an edge's out-degree, the count is at most
`|w| · |states| · (|edges| · D · (N² + N⁴) + N²)`. -/
theorem leadTableCost_le {states : List S} {A : Automaton S Γ} {N D : Nat}
    (hN : 2 ^ states.length ≤ N) (hdeg : ∀ e ∈ A.edges, e.targets.length ≤ D)
    (w : List Γ) :
    leadTableCost states A w ≤
      w.length * (states.length * (A.edges.length * (D * stepBound N) + N * N)) :=
  Proofs.Computability.Pds.Obligation.leadTableCost_le hN hdeg w

end Dp

/-! ## The optimized saturation round

The optimized round proposes **exactly** the original round's edges, so everything proved
about `Saturation.satStep` transfers. The original `Saturation.leadSets` enumeration is not
called on this path. -/

section Round

variable {P X : Type u} [DecidableEq P] [DecidableEq X] [DecidableEq Γ]

theorem mem_satCandidatesDp_iff {states : List (P ⊕ X)} {s : System P Γ}
    {A : Automaton (P ⊕ X) Γ}
    (hstates : ∀ e ∈ A.edges, ∀ q ∈ e.targets, q ∈ states)
    (hroots : ∀ r ∈ s.rules, ∀ tg ∈ r.targets, (Sum.inl tg.location : P ⊕ X) ∈ states)
    {e : Edge (P ⊕ X) Γ} :
    e ∈ satCandidatesDp states s A ↔
      ∃ r ∈ s.rules, ∃ parts,
        List.Forall₂ (fun tg T => A.Leads (Sum.inl (Target.location tg))
          (Target.push tg) T) r.targets parts ∧
        e = ⟨Sum.inl r.source, r.pop, canon states parts.flatten⟩ :=
  Proofs.Computability.Pds.Obligation.mem_satCandidatesDp_iff hstates hroots

/-- **The optimized round proposes exactly the original's edges.** -/
theorem mem_satCandidatesDp_iff_mem_satCandidates {states : List (P ⊕ X)}
    {s : System P Γ} {A : Automaton (P ⊕ X) Γ}
    (hstates : ∀ e ∈ A.edges, ∀ q ∈ e.targets, q ∈ states)
    (hroots : ∀ r ∈ s.rules, ∀ tg ∈ r.targets, (Sum.inl tg.location : P ⊕ X) ∈ states)
    {e : Edge (P ⊕ X) Γ} :
    e ∈ satCandidatesDp states s A ↔ e ∈ satCandidates states s A :=
  Proofs.Computability.Pds.Obligation.mem_satCandidatesDp_iff_mem_satCandidates hstates
    hroots

/-- **The optimized round is the original round**, edge for edge up to membership — which is
the equality every statement about the round is phrased with. -/
theorem mem_satStepDp_iff {states : List (P ⊕ X)} {s : System P Γ}
    {A : Automaton (P ⊕ X) Γ}
    (hstates : ∀ e ∈ A.edges, ∀ q ∈ e.targets, q ∈ states)
    (hroots : ∀ r ∈ s.rules, ∀ tg ∈ r.targets, (Sum.inl tg.location : P ⊕ X) ∈ states)
    {e : Edge (P ⊕ X) Γ} :
    e ∈ (satStepDp states s A).edges ↔ e ∈ (satStep states s A).edges :=
  Proofs.Computability.Pds.Obligation.mem_satStepDp_iff hstates hroots

theorem final_satStepDp {states : List (P ⊕ X)} {s : System P Γ}
    {A : Automaton (P ⊕ X) Γ} : (satStepDp states s A).final = A.final := rfl

end Round

end Silmaril.Computability.Pds.Obligation
