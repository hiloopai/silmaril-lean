module

public import Silmaril.Computability.Pds.Saturation.Defs
import Silmaril.Proofs.Computability.Pds.Saturation

public section

namespace Silmaril.Computability.Pds.Saturation

universe u v

variable {S : Type u} {Γ : Type v}

/-! ## Obligation sets

Everything about an obligation set is by membership, so duplicates and order never
matter. -/

theorem acceptsAll_congr {A : Automaton S Γ} {T T' : List S} {w : List Γ}
    (h : ∀ q, q ∈ T ↔ q ∈ T') : A.AcceptsAll T w ↔ A.AcceptsAll T' w :=
  Proofs.Computability.Pds.Saturation.acceptsAll_congr h

theorem acceptsAll_flatten_iff {A : Automaton S Γ} {parts : List (List S)} {w : List Γ} :
    A.AcceptsAll parts.flatten w ↔ ∀ T ∈ parts, A.AcceptsAll T w :=
  Proofs.Computability.Pds.Saturation.acceptsAll_flatten_iff

/-- **An empty obligation set accepts whatever follows.** The vacuous obligation, which is
what the system's vacuous rule becomes. -/
theorem Automaton.accepts_of_targets_nil {A : Automaton S Γ} {q : S} {γ : Γ} {w : List Γ}
    {e : Edge S Γ} (he : e ∈ A.edges) (hsource : e.source = q) (hletter : e.letter = γ)
    (hnil : e.targets = []) : A.Accepts q (γ :: w) :=
  Proofs.Computability.Pds.Saturation.accepts_of_targets_nil he hsource hletter hnil

/-! ## Monotonicity in the edges -/

theorem Automaton.Accepts.mono {A B : Automaton S Γ}
    (hedges : ∀ e ∈ A.edges, e ∈ B.edges) (hfinal : ∀ q ∈ A.final, q ∈ B.final)
    {q : S} {w : List Γ} (h : A.Accepts q w) : B.Accepts q w :=
  Proofs.Computability.Pds.Saturation.accepts_mono hedges hfinal h

/-! ## Prefix composition

`LeadsEach` is `List.Forall₂`; the mutual definition only dodges Lean's restriction on
nesting an inductive inside `List.Forall₂`. -/

theorem leadsEach_iff_forall₂ {A : Automaton S Γ} {w : List Γ} {qs : List S}
    {parts : List (List S)} :
    A.LeadsEach qs w parts ↔ List.Forall₂ (fun q T => A.Leads q w T) qs parts :=
  Proofs.Computability.Pds.Saturation.leadsEach_iff_forall₂

theorem Automaton.leads_nil_iff {A : Automaton S Γ} {q : S} {T : List S} :
    A.Leads q [] T ↔ T = [q] :=
  Proofs.Computability.Pds.Saturation.leads_nil_iff

/-- **Composition.** Reading `w` from `q` into `T`, with all of `T` accepting `v`, is `q`
accepting `w ++ v`. -/
theorem Automaton.accepts_append_of_leads {A : Automaton S Γ} {v w : List Γ} {q : S}
    {T : List S} (h : A.Leads q w T) (hall : A.AcceptsAll T v) : A.Accepts q (w ++ v) :=
  Proofs.Computability.Pds.Saturation.accepts_append_of_leads w q T h hall

/-- **Factoring.** If `q` accepts `w ++ v` then reading `w` leaves some obligation set all
of which accepts `v`. Together with composition this says `Leads` is the prefix composition
of the automaton. -/
theorem Automaton.exists_leads_of_accepts_append {A : Automaton S Γ} {v w : List Γ} {q : S}
    (h : A.Accepts q (w ++ v)) : ∃ T, A.Leads q w T ∧ A.AcceptsAll T v :=
  Proofs.Computability.Pds.Saturation.exists_leads_of_accepts_append w q h

/-! ## Computing the obligation sets -/

section Executable

variable [DecidableEq S] [DecidableEq Γ]

/-- **`leadSets` computes `Leads` exactly.** -/
theorem mem_leadSets_iff {A : Automaton S Γ} {w : List Γ} {q : S} {T : List S} :
    T ∈ leadSets A q w ↔ A.Leads q w T :=
  Proofs.Computability.Pds.Saturation.mem_leadSets_iff w q T

theorem mem_canon_iff {states T : List S} {q : S} :
    q ∈ canon states T ↔ q ∈ states ∧ q ∈ T :=
  Proofs.Computability.Pds.Saturation.mem_canon_iff

theorem canon_sublist {states T : List S} : List.Sublist (canon states T) states :=
  Proofs.Computability.Pds.Saturation.canon_sublist

theorem mem_canon_iff_of_subset {states T : List S} (h : ∀ q ∈ T, q ∈ states) (q : S) :
    q ∈ canon states T ↔ q ∈ T :=
  Proofs.Computability.Pds.Saturation.mem_canon_iff_of_subset h q

omit [DecidableEq S] [DecidableEq Γ] in
/-- **The size of the candidate universe**: one edge per source, letter and obligation set
drawn from the sublists of the states. -/
theorem length_candidateEdges (states : List S) (letters : List Γ) :
    (candidateEdges states letters).length
      = states.length * (letters.length * 2 ^ states.length) :=
  Proofs.Computability.Pds.Saturation.length_candidateEdges states letters

omit [DecidableEq S] [DecidableEq Γ] in
theorem mem_candidateEdges {states : List S} {letters : List Γ} {e : Edge S Γ}
    (hsource : e.source ∈ states) (hletter : e.letter ∈ letters)
    (htargets : List.Sublist e.targets states) : e ∈ candidateEdges states letters :=
  Proofs.Computability.Pds.Saturation.mem_candidateEdges hsource hletter htargets

omit [DecidableEq S] [DecidableEq Γ] in
/-- **The edge bound** for an automaton whose edges are distinct candidates. -/
theorem length_edges_le {A : Automaton S Γ} {states : List S} {letters : List Γ}
    (hnodup : A.edges.Nodup) (hsub : ∀ e ∈ A.edges, e ∈ candidateEdges states letters) :
    A.edges.length ≤ states.length * (letters.length * 2 ^ states.length) :=
  Proofs.Computability.Pds.Saturation.length_edges_le hnodup hsub

end Executable

/-! ## The saturation round -/

variable {P : Type u} {X : Type u}

section Saturation

variable [DecidableEq P] [DecidableEq X] [DecidableEq Γ]

/-- What one round proposes: an edge per rule and per choice of obligation sets for its
replacement words, into the canonicalized union. -/
theorem mem_satCandidates_iff {states : List (P ⊕ X)} {s : System P Γ}
    {A : Automaton (P ⊕ X) Γ} {e : Edge (P ⊕ X) Γ} :
    e ∈ satCandidates states s A ↔
      ∃ r ∈ s.rules, ∃ parts,
        List.Forall₂ (fun tg T => A.Leads (Sum.inl (Target.location tg))
          (Target.push tg) T) r.targets parts ∧
        e = ⟨Sum.inl r.source, r.pop, canon states parts.flatten⟩ :=
  Proofs.Computability.Pds.Saturation.mem_satCandidates_iff

/-! ### Edge membership is all a round reads

`Automaton.Leads` mentions the automaton only through `e ∈ A.edges`, so two tables with the same
edge **members** propose the same candidates and leave the same round. That is what makes one
round's output usable as the next round's input: a machine that inserts the candidates one record
at a time leaves a table that is member-equal to `satStep`'s, not equal to it. -/

omit [DecidableEq Γ] in
theorem leads_edges_congr {B C : Automaton S Γ} (h : ∀ x, x ∈ B.edges ↔ x ∈ C.edges)
    (w : List Γ) (q : S) (T : List S) (hL : B.Leads q w T) : C.Leads q w T :=
  Proofs.Computability.Pds.Saturation.leads_edges_congr h w q T hL

theorem satCandidates_mem_congr {states : List (P ⊕ X)} {s : System P Γ}
    {B C : Automaton (P ⊕ X) Γ} (h : ∀ x, x ∈ B.edges ↔ x ∈ C.edges)
    (e : Edge (P ⊕ X) Γ) :
    e ∈ satCandidates states s B ↔ e ∈ satCandidates states s C :=
  Proofs.Computability.Pds.Saturation.satCandidates_mem_congr h e

theorem saturate_final {states : List (P ⊕ X)} {s : System P Γ} (n : Nat)
    (A : Automaton (P ⊕ X) Γ) : (saturate states s A n).final = A.final :=
  Proofs.Computability.Pds.Saturation.saturate_final n A

theorem satStep_mem_congr {states : List (P ⊕ X)} {s : System P Γ}
    {B C : Automaton (P ⊕ X) Γ} (h : ∀ x, x ∈ B.edges ↔ x ∈ C.edges)
    (x : Edge (P ⊕ X) Γ) :
    x ∈ (satStep states s B).edges ↔ x ∈ (satStep states s C).edges :=
  Proofs.Computability.Pds.Saturation.satStep_mem_congr h x

theorem saturate_mem_congr {states : List (P ⊕ X)} {s : System P Γ} (n : Nat)
    {B C : Automaton (P ⊕ X) Γ} (h : ∀ x, x ∈ B.edges ↔ x ∈ C.edges)
    (x : Edge (P ⊕ X) Γ) :
    x ∈ (saturate states s B n).edges ↔ x ∈ (saturate states s C n).edges :=
  Proofs.Computability.Pds.Saturation.saturate_mem_congr n h x

/-- **Rounds compose**: `k + n` rounds are `n` rounds on what `k` rounds leave. -/
theorem saturate_add {states : List (P ⊕ X)} {s : System P Γ} (n k : Nat)
    (A : Automaton (P ⊕ X) Γ) :
    saturate states s A (k + n) = saturate states s (saturate states s A k) n :=
  Proofs.Computability.Pds.Saturation.saturate_add n k A

/-- **One round, then the rest**: rounding and then iterating is iterating and then rounding, so
a machine that runs a round and loops on what it leaves computes `saturate`. -/
theorem saturate_succ_shift {states : List (P ⊕ X)} {s : System P Γ} (n : Nat)
    (A : Automaton (P ⊕ X) Γ) :
    saturate states s A (n + 1) = saturate states s (satStep states s A) n :=
  Proofs.Computability.Pds.Saturation.saturate_succ_shift n A

/-- **The empty branch set, explicitly.** A rule with no targets contributes an edge with an
empty obligation set, which accepts whatever follows — matching the rule's own vacuous
reachability. -/
theorem mem_satCandidates_of_targets_nil {states : List (P ⊕ X)} {s : System P Γ}
    {A : Automaton (P ⊕ X) Γ} {r : Rule P Γ} (hr : r ∈ s.rules) (hnil : r.targets = []) :
    (⟨Sum.inl r.source, r.pop, []⟩ : Edge (P ⊕ X) Γ) ∈ satCandidates states s A :=
  Proofs.Computability.Pds.Saturation.mem_satCandidates_of_targets_nil hr hnil

theorem edges_subset_satStep {states : List (P ⊕ X)} {s : System P Γ}
    {A : Automaton (P ⊕ X) Γ} : ∀ e ∈ A.edges, e ∈ (satStep states s A).edges :=
  Proofs.Computability.Pds.Saturation.edges_subset_satStep

theorem final_satStep {states : List (P ⊕ X)} {s : System P Γ}
    {A : Automaton (P ⊕ X) Γ} : (satStep states s A).final = A.final := rfl

theorem satStep_nodup {states : List (P ⊕ X)} {s : System P Γ}
    {A : Automaton (P ⊕ X) Γ} (h : A.edges.Nodup) : (satStep states s A).edges.Nodup :=
  Proofs.Computability.Pds.Saturation.satStep_nodup h

/-- **A round that adds nothing is saturated.** This is the bridge from the executable
round to the specification `SatClosed` the correctness direction is stated for. -/
theorem satClosed_of_satStep_subset {states : List (P ⊕ X)} {s : System P Γ}
    {A : Automaton (P ⊕ X) Γ}
    (hstates : ∀ e ∈ A.edges, ∀ q ∈ e.targets, q ∈ states)
    (hroots : ∀ r ∈ s.rules, ∀ tg ∈ r.targets, (Sum.inl tg.location : P ⊕ X) ∈ states)
    (h : ∀ e ∈ (satStep states s A).edges, e ∈ A.edges) : SatClosed s A :=
  Proofs.Computability.Pds.Saturation.satClosed_of_satStep_subset hstates hroots h

/-! ### Iterating the round -/

theorem edges_subset_saturate {states : List (P ⊕ X)} {s : System P Γ}
    {A : Automaton (P ⊕ X) Γ} (n : Nat) :
    ∀ e ∈ A.edges, e ∈ (saturate states s A n).edges :=
  Proofs.Computability.Pds.Saturation.edges_subset_saturate n

theorem final_saturate {states : List (P ⊕ X)} {s : System P Γ}
    {A : Automaton (P ⊕ X) Γ} (n : Nat) : (saturate states s A n).final = A.final :=
  Proofs.Computability.Pds.Saturation.final_saturate n

theorem saturate_nodup {states : List (P ⊕ X)} {s : System P Γ}
    {A : Automaton (P ⊕ X) Γ} (h : A.edges.Nodup) (n : Nat) :
    (saturate states s A n).edges.Nodup :=
  Proofs.Computability.Pds.Saturation.saturate_nodup h n

/-- **Every round's edge count is bounded** by the candidate universe. -/
theorem length_edges_saturate_le {states : List (P ⊕ X)} {letters : List Γ}
    {s : System P Γ} {A : Automaton (P ⊕ X) Γ} (hnodup : A.edges.Nodup)
    (hA : ∀ e ∈ A.edges, e ∈ candidateEdges states letters)
    (hsource : ∀ r ∈ s.rules, (Sum.inl r.source : P ⊕ X) ∈ states)
    (hpop : ∀ r ∈ s.rules, r.pop ∈ letters) (n : Nat) :
    (saturate states s A n).edges.length
      ≤ states.length * (letters.length * 2 ^ states.length) :=
  Proofs.Computability.Pds.Saturation.length_edges_saturate_le hnodup hA hsource hpop n

/-- **The round bound.** Saturation reaches a saturated automaton within
`|states| · |letters| · 2 ^ |states|` rounds: the edge set grows strictly at every round
that adds anything, and is bounded by the candidate universe.

This bounds **rounds**, nothing else. It says nothing about the work inside a round, about
the size of the encoding, or about any machine model, so it is not a time bound and no
complexity-class claim follows from it. -/
theorem exists_satClosed_saturate {states : List (P ⊕ X)} {letters : List Γ}
    {s : System P Γ} {A : Automaton (P ⊕ X) Γ} (hnodup : A.edges.Nodup)
    (hA : ∀ e ∈ A.edges, e ∈ candidateEdges states letters)
    (hsource : ∀ r ∈ s.rules, (Sum.inl r.source : P ⊕ X) ∈ states)
    (hpop : ∀ r ∈ s.rules, r.pop ∈ letters)
    (hroots : ∀ r ∈ s.rules, ∀ tg ∈ r.targets, (Sum.inl tg.location : P ⊕ X) ∈ states) :
    ∃ n ≤ states.length * (letters.length * 2 ^ states.length),
      SatClosed s (saturate states s A n) :=
  Proofs.Computability.Pds.Saturation.exists_satClosed_saturate hnodup hA hsource hpop hroots

end Saturation

/-! ## Executable acceptance -/

section Check

variable [DecidableEq S] [DecidableEq Γ]

omit [DecidableEq S] [DecidableEq Γ] in
theorem Automaton.accepts_nil_iff {A : Automaton S Γ} {q : S} :
    A.Accepts q [] ↔ q ∈ A.final :=
  Proofs.Computability.Pds.Saturation.accepts_nil_iff

omit [DecidableEq S] [DecidableEq Γ] in
theorem Automaton.accepts_cons_iff {A : Automaton S Γ} {q : S} {γ : Γ} {w : List Γ} :
    A.Accepts q (γ :: w) ↔
      ∃ e ∈ A.edges, e.source = q ∧ e.letter = γ ∧ ∀ t ∈ e.targets, A.Accepts t w :=
  Proofs.Computability.Pds.Saturation.accepts_cons_iff

omit [DecidableEq S] [DecidableEq Γ] in
/-- **Acceptance is a final obligation set**: reading the word and then accepting nothing is
exactly some obligation set the word leads to being entirely final. That is what a machine can
decide from a suffix table — one set at a time, one declaration at a time. -/
theorem accepts_iff_exists_leads_final {A : Automaton S Γ} (q : S) (w : List Γ) :
    A.Accepts q w ↔ ∃ T, A.Leads q w T ∧ ∀ p ∈ T, p ∈ A.final :=
  Proofs.Computability.Pds.Saturation.accepts_iff_exists_leads_final q w

omit [DecidableEq S] [DecidableEq Γ] in
/-- **The obligation sets stay inside the declarations.** -/
theorem leads_mem_states {A : Automaton S Γ} {states : List S}
    (hstates : ∀ e ∈ A.edges, ∀ q ∈ e.targets, q ∈ states) (w : List Γ) (q : S)
    (hq : q ∈ states) (T : List S) (hL : A.Leads q w T) : ∀ p ∈ T, p ∈ states :=
  Proofs.Computability.Pds.Saturation.leads_mem_states hstates w q hq T hL

omit [DecidableEq S] [DecidableEq Γ] in
/-- **Acceptance reads the edges only through membership.** Two automata with the same final
states whose edge lists have the same members accept the same words — which is what lets a machine
whose table is only *member-equal* to the saturation's decide the saturation's own question. -/
theorem accepts_edges_congr {B C : Automaton S Γ} (h : ∀ x, x ∈ B.edges ↔ x ∈ C.edges)
    (hf : B.final = C.final) (q : S) (w : List Γ) : B.Accepts q w ↔ C.Accepts q w :=
  Proofs.Computability.Pds.Saturation.accepts_edges_congr h hf q w

/-- **And so does the executable check.** -/
theorem acceptsCheck_edges_congr {B C : Automaton S Γ} (h : ∀ x, x ∈ B.edges ↔ x ∈ C.edges)
    (hf : B.final = C.final) (q : S) (w : List Γ) : acceptsCheck B q w = acceptsCheck C q w :=
  Proofs.Computability.Pds.Saturation.acceptsCheck_edges_congr h hf q w

/-- **The Boolean acceptance check decides acceptance.** -/
theorem acceptsCheck_eq_true_iff {A : Automaton S Γ} {w : List Γ} {q : S} :
    acceptsCheck A q w = true ↔ A.Accepts q w :=
  Proofs.Computability.Pds.Saturation.acceptsCheck_eq_true_iff w q

end Check

/-! ## A round that adds nothing is a literal fixed point -/

section Fixpoint

variable [DecidableEq P] [DecidableEq X] [DecidableEq Γ]

theorem satStep_eq_self {states : List (P ⊕ X)} {s : System P Γ}
    {A : Automaton (P ⊕ X) Γ} (h : ∀ e ∈ (satStep states s A).edges, e ∈ A.edges) :
    satStep states s A = A :=
  Proofs.Computability.Pds.Saturation.satStep_eq_self h

theorem saturate_eq_of_stable {states : List (P ⊕ X)} {s : System P Γ}
    {A : Automaton (P ⊕ X) Γ} {k : Nat}
    (hk : satStep states s (saturate states s A k) = saturate states s A k) (n : Nat)
    (hn : k ≤ n) : saturate states s A n = saturate states s A k :=
  Proofs.Computability.Pds.Saturation.saturate_eq_of_stable hk n hn

/-- **The fixed point at the bound.** Every round at or past the candidate count is
saturated for the system, so the bound is a usable number of rounds and not just an
existence statement. -/
theorem satClosed_saturate_of_le {states : List (P ⊕ X)} {letters : List Γ}
    {s : System P Γ} {A : Automaton (P ⊕ X) Γ} (hnodup : A.edges.Nodup)
    (hA : ∀ e ∈ A.edges, e ∈ candidateEdges states letters)
    (hsource : ∀ r ∈ s.rules, (Sum.inl r.source : P ⊕ X) ∈ states)
    (hpop : ∀ r ∈ s.rules, r.pop ∈ letters)
    (hroots : ∀ r ∈ s.rules, ∀ tg ∈ r.targets, (Sum.inl tg.location : P ⊕ X) ∈ states)
    {n : Nat} (hn : states.length * (letters.length * 2 ^ states.length) ≤ n) :
    SatClosed s (saturate states s A n) :=
  Proofs.Computability.Pds.Saturation.satClosed_saturate_of_le hnodup hA hsource hpop
    hroots hn

end Fixpoint

/-! ## The correctness direction that is proved

**Completeness of saturation.** Everything the system can reach the target set from is
accepted by a saturated automaton. The converse — soundness, that everything a saturated
automaton accepts does reach the target set — is **not** proved; see
[docs/projects/computability/apds-saturation.md](../../../../docs/projects/computability/apds-saturation.md) for the
exact missing lemma. -/

theorem accepts_of_reaches {s : System P Γ} {A A₀ : Automaton (P ⊕ X) Γ}
    (hclosed : SatClosed s A) (hedges : ∀ e ∈ A₀.edges, e ∈ A.edges)
    (hfinal : ∀ q ∈ A₀.final, q ∈ A.final) {tgt : Config P Γ → Prop}
    (htarget : ∀ c, tgt c → configSet A₀ c) {c : Config P Γ} (h : s.Reaches tgt c) :
    configSet A c :=
  Proofs.Computability.Pds.Saturation.accepts_of_reaches hclosed hedges hfinal htarget h

/-! ## Soundness, and the decision procedure

Soundness is proved by fixing a semantic interpretation of the automaton's states — a
control root asks the reachability question, an auxiliary state asks acceptance by the input
automaton — and showing every edge is *locally valid* for it. No index on the age of an edge
is needed. `Interp` and `EdgeValid` are the proof's own notions and live in
`Silmaril.Proofs.Computability.Pds.Saturation`. -/

section Soundness

variable [DecidableEq P] [DecidableEq X] [DecidableEq Γ]

/-- **Soundness of saturation.** Every configuration a round accepts is one from which the
system reaches the target set.

The hypotheses are the standard ones of the construction: the input automaton has no edge
into a control root (`NoRootTargets`), it denotes **at most** the target set
(`hdenote`), its edges are candidates, and the state and letter lists cover the system. -/
theorem reaches_of_accepts {states : List (P ⊕ X)} {letters : List Γ} {s : System P Γ}
    {tgt : Config P Γ → Prop} {A₀ : Automaton (P ⊕ X) Γ} (hroot : NoRootTargets A₀)
    (hdenote : ∀ c, configSet A₀ c → tgt c)
    (hA : ∀ e ∈ A₀.edges, e ∈ candidateEdges states letters)
    (hsource : ∀ r ∈ s.rules, (Sum.inl r.source : P ⊕ X) ∈ states)
    (hpop : ∀ r ∈ s.rules, r.pop ∈ letters)
    (hroots : ∀ r ∈ s.rules, ∀ tg ∈ r.targets, (Sum.inl tg.location : P ⊕ X) ∈ states)
    (n : Nat) {c : Config P Γ} (h : configSet (saturate states s A₀ n) c) :
    s.Reaches tgt c :=
  Proofs.Computability.Pds.Saturation.reaches_of_accepts (letters := letters) hroot hdenote
    hA hsource hpop hroots n h

/-- **Reachability is exactly acceptance by the saturated automaton.** Soundness and
completeness together, at any round at or past the candidate count. The input automaton must
denote the target set **exactly** — both `hdenote` and `hdenote'`. -/
theorem reaches_iff_configSet_saturate {states : List (P ⊕ X)} {letters : List Γ}
    {s : System P Γ} {tgt : Config P Γ → Prop} {A₀ : Automaton (P ⊕ X) Γ}
    (hnodup : A₀.edges.Nodup) (hroot : NoRootTargets A₀)
    (hdenote : ∀ c, configSet A₀ c → tgt c) (hdenote' : ∀ c, tgt c → configSet A₀ c)
    (hA : ∀ e ∈ A₀.edges, e ∈ candidateEdges states letters)
    (hsource : ∀ r ∈ s.rules, (Sum.inl r.source : P ⊕ X) ∈ states)
    (hpop : ∀ r ∈ s.rules, r.pop ∈ letters)
    (hroots : ∀ r ∈ s.rules, ∀ tg ∈ r.targets, (Sum.inl tg.location : P ⊕ X) ∈ states)
    {n : Nat} (hn : states.length * (letters.length * 2 ^ states.length) ≤ n)
    {c : Config P Γ} :
    configSet (saturate states s A₀ n) c ↔ s.Reaches tgt c :=
  Proofs.Computability.Pds.Saturation.reaches_iff_configSet_saturate (letters := letters)
    hnodup hroot hdenote hdenote' hA hsource hpop hroots hn

/-- **The executable decision procedure.** Under the finite regular-target hypotheses, the
Boolean check on the computed saturated automaton decides whether the system reaches the
target set.

This is a decision procedure in the sense that it is a `Bool` with a proved `iff`. It is
**not** a complexity statement: see
[docs/projects/computability/apds-saturation.md](../../../../docs/projects/computability/apds-saturation.md) for the
runtime accounting that is still missing. -/
theorem reaches_iff_acceptsCheck {states : List (P ⊕ X)} {letters : List Γ}
    {s : System P Γ} {tgt : Config P Γ → Prop} {A₀ : Automaton (P ⊕ X) Γ}
    (hnodup : A₀.edges.Nodup) (hroot : NoRootTargets A₀)
    (hdenote : ∀ c, configSet A₀ c → tgt c) (hdenote' : ∀ c, tgt c → configSet A₀ c)
    (hA : ∀ e ∈ A₀.edges, e ∈ candidateEdges states letters)
    (hsource : ∀ r ∈ s.rules, (Sum.inl r.source : P ⊕ X) ∈ states)
    (hpop : ∀ r ∈ s.rules, r.pop ∈ letters)
    (hroots : ∀ r ∈ s.rules, ∀ tg ∈ r.targets, (Sum.inl tg.location : P ⊕ X) ∈ states)
    {n : Nat} (hn : states.length * (letters.length * 2 ^ states.length) ≤ n)
    {c : Config P Γ} :
    acceptsCheck (saturate states s A₀ n) (Sum.inl c.location) c.stack = true ↔
      s.Reaches tgt c :=
  Proofs.Computability.Pds.Saturation.reaches_iff_acceptsCheck (letters := letters)
    hnodup hroot hdenote hdenote' hA hsource hpop hroots hn

end Soundness

/-! ## Relativized to a domain of states

A target automaton built from finite data cannot describe a target set that is unbounded in
the control locations. These variants ask the denotation hypotheses only at the roots the
construction can look at, named by `Dom`. They are what the
[decision bridge](../Bridge/Thms.lean) uses. -/

section Dom

variable [DecidableEq P] [DecidableEq X] [DecidableEq Γ]

/-- **Soundness, relativized.** -/
theorem reaches_of_accepts_dom {states : List (P ⊕ X)} {letters : List Γ} {s : System P Γ}
    {tgt : Config P Γ → Prop} {A₀ : Automaton (P ⊕ X) Γ} {Dom : (P ⊕ X) → Prop}
    (hroot : NoRootTargets A₀)
    (hdenote : ∀ p : P, Dom (Sum.inl p) → ∀ β, A₀.Accepts (Sum.inl p) β → tgt ⟨p, β⟩)
    (hsrc : ∀ e ∈ A₀.edges, Dom e.source) (hfin : ∀ q ∈ A₀.final, Dom q)
    (hA : ∀ e ∈ A₀.edges, e ∈ candidateEdges states letters)
    (hsource : ∀ r ∈ s.rules, (Sum.inl r.source : P ⊕ X) ∈ states)
    (hpop : ∀ r ∈ s.rules, r.pop ∈ letters)
    (hroots : ∀ r ∈ s.rules, ∀ tg ∈ r.targets, (Sum.inl tg.location : P ⊕ X) ∈ states)
    (n : Nat) {c : Config P Γ} (h : configSet (saturate states s A₀ n) c) :
    s.Reaches tgt c :=
  Proofs.Computability.Pds.Saturation.reaches_of_accepts_dom (letters := letters) hroot
    hdenote hsrc hfin hA hsource hpop hroots n h

omit [DecidableEq P] [DecidableEq X] [DecidableEq Γ] in
/-- **Completeness, relativized.** -/
theorem accepts_of_reaches_dom {s : System P Γ} {A A₀ : Automaton (P ⊕ X) Γ}
    {Dom : (P ⊕ X) → Prop} (hclosed : SatClosed s A)
    (hedges : ∀ e ∈ A₀.edges, e ∈ A.edges) (hfinal : ∀ q ∈ A₀.final, q ∈ A.final)
    {tgt : Config P Γ → Prop}
    (htarget : ∀ c, Dom (Sum.inl c.location) → tgt c → configSet A₀ c)
    (hdomRule : ∀ r ∈ s.rules, ∀ tg ∈ r.targets, Dom (Sum.inl (Target.location tg)))
    {c : Config P Γ} (h : s.Reaches tgt c) (hc : Dom (Sum.inl c.location)) :
    configSet A c :=
  Proofs.Computability.Pds.Saturation.accepts_of_reaches_dom hclosed hedges hfinal htarget
    hdomRule h hc

/-- **The relativized decision procedure.** The Boolean check decides reachability at every
configuration whose control location satisfies `Dom`, assuming the target automaton
describes the target set exactly at the `Dom` roots. -/
theorem reaches_iff_acceptsCheck_dom {states : List (P ⊕ X)} {letters : List Γ}
    {s : System P Γ} {tgt : Config P Γ → Prop} {A₀ : Automaton (P ⊕ X) Γ}
    {Dom : (P ⊕ X) → Prop} (hnodup : A₀.edges.Nodup) (hroot : NoRootTargets A₀)
    (hdenote : ∀ p : P, Dom (Sum.inl p) → ∀ β, A₀.Accepts (Sum.inl p) β → tgt ⟨p, β⟩)
    (hdenote' : ∀ c, Dom (Sum.inl c.location) → tgt c → configSet A₀ c)
    (hsrc : ∀ e ∈ A₀.edges, Dom e.source) (hfin : ∀ q ∈ A₀.final, Dom q)
    (hA : ∀ e ∈ A₀.edges, e ∈ candidateEdges states letters)
    (hsource : ∀ r ∈ s.rules, (Sum.inl r.source : P ⊕ X) ∈ states)
    (hpop : ∀ r ∈ s.rules, r.pop ∈ letters)
    (hroots : ∀ r ∈ s.rules, ∀ tg ∈ r.targets, (Sum.inl tg.location : P ⊕ X) ∈ states)
    (hdomRule : ∀ r ∈ s.rules, ∀ tg ∈ r.targets, Dom (Sum.inl (Target.location tg)))
    {n : Nat} (hn : states.length * (letters.length * 2 ^ states.length) ≤ n)
    {c : Config P Γ} (hc : Dom (Sum.inl c.location)) :
    acceptsCheck (saturate states s A₀ n) (Sum.inl c.location) c.stack = true ↔
      s.Reaches tgt c :=
  Proofs.Computability.Pds.Saturation.reaches_iff_acceptsCheck_dom (letters := letters)
    hnodup hroot hdenote hdenote' hsrc hfin hA hsource hpop hroots hdomRule hn hc

/-- **The relativized decision procedure, from a stability check.** The round bound is
astronomically large, so this form takes instead a decidable check that one more round adds
nothing. -/
theorem reaches_iff_acceptsCheck_dom_of_stable {states : List (P ⊕ X)} {letters : List Γ}
    {s : System P Γ} {tgt : Config P Γ → Prop} {A₀ : Automaton (P ⊕ X) Γ}
    {Dom : (P ⊕ X) → Prop} (hroot : NoRootTargets A₀)
    (hdenote : ∀ p : P, Dom (Sum.inl p) → ∀ β, A₀.Accepts (Sum.inl p) β → tgt ⟨p, β⟩)
    (hdenote' : ∀ c, Dom (Sum.inl c.location) → tgt c → configSet A₀ c)
    (hsrc : ∀ e ∈ A₀.edges, Dom e.source) (hfin : ∀ q ∈ A₀.final, Dom q)
    (hA : ∀ e ∈ A₀.edges, e ∈ candidateEdges states letters)
    (hsource : ∀ r ∈ s.rules, (Sum.inl r.source : P ⊕ X) ∈ states)
    (hpop : ∀ r ∈ s.rules, r.pop ∈ letters)
    (hroots : ∀ r ∈ s.rules, ∀ tg ∈ r.targets, (Sum.inl tg.location : P ⊕ X) ∈ states)
    (hdomRule : ∀ r ∈ s.rules, ∀ tg ∈ r.targets, Dom (Sum.inl (Target.location tg)))
    {n : Nat}
    (hstable : ∀ e ∈ (satStep states s (saturate states s A₀ n)).edges,
      e ∈ (saturate states s A₀ n).edges)
    {c : Config P Γ} (hc : Dom (Sum.inl c.location)) :
    acceptsCheck (saturate states s A₀ n) (Sum.inl c.location) c.stack = true ↔
      s.Reaches tgt c :=
  Proofs.Computability.Pds.Saturation.reaches_iff_acceptsCheck_dom_of_stable
    (letters := letters) hroot hdenote hdenote' hsrc hfin hA hsource hpop hroots hdomRule
    hstable hc

end Dom

end Silmaril.Computability.Pds.Saturation
