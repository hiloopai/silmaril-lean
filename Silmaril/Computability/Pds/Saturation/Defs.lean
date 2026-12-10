module

public import Silmaril.Computability.Pds.Thms
public import Mathlib.Data.List.Sections
public import Mathlib.Data.List.Sublists

/-!
# Alternating word automata and the saturation round

The reachability sets of an alternating pushdown system are *regular* in the stack, and the
standard way to compute them is to represent a set of configurations by an alternating word
automaton over the stack alphabet whose states include the system's control locations — a
*P-automaton* — and then to **saturate** it: keep adding transitions until no rule of the
system yields a new one. The construction is Bouajjani, Esparza and Maler (*Reachability
Analysis of Pushdown Automata: Application to Model-Checking*, CONCUR 1997, LNCS 1243,
135–150), in the alternating form used by Cachat (*Symbolic Strategy Synthesis for Games on
Pushdown Graphs*, ICALP 2002).

This module defines the automaton, its finite-word acceptance, the prefix-composition
relation the saturation rule is phrased with, and an **executable** saturation round. What
is proved about it, and what is not, is listed in
[docs/projects/computability/apds-saturation.md](../../../../docs/projects/computability/apds-saturation.md); in
particular **no complexity claim of any kind is made here**, and only one of the two
correctness directions is proved.

## The automaton

An `Edge` is `q --γ--> T`: from `q`, reading `γ`, *every* state of the obligation set `T`
must accept the rest of the word. Obligation sets are `List`s and every statement about them
is by membership, so duplicates and order never matter (`Thms.accepts_congr_targets`).

* **An edge with an empty obligation set accepts whatever follows**
  (`Thms.accepts_of_targets_nil`): the obligation is vacuous. This is the counterpart of the
  empty rule `⟨p, γ⟩ ↪ ∅` of the system, and the saturation round below produces exactly
  such an edge from such a rule (`Thms.mem_satStep_of_targets_nil`).
* `Accepts A q w` is finite-word acceptance: the empty word is accepted from a final state,
  and `γ :: w` from `q` when some edge out of `q` reading `γ` has all of its obligations
  accept `w`. It is an inductive predicate, so acceptance is a finite tree.

## Prefix composition

`Leads A q w T` is the relation written `q --w--> T`: reading the word `w` from `q` leaves
exactly the obligations `T`. It is mutually inductive with `LeadsEach`, which pairs one
obligation set with each state of a list; `Thms.leadsEach_iff_forall₂` identifies
`LeadsEach` with `List.Forall₂`, and the mutual definition is only there because Lean does
not accept `List.Forall₂` nested inside the inductive being defined.

The two facts that make `Leads` the right notion are proved in `Thms`:

* `accepts_append_of_leads` — composition: `q --w--> T` and all of `T` accepting `v` give
  `q` accepting `w ++ v`;
* `exists_leads_of_accepts_append` — factoring: `q` accepting `w ++ v` gives some `T` with
  `q --w--> T` and all of `T` accepting `v`.

`leadSets A q w` computes all the `T` with `q --w--> T` (`Thms.mem_leadSets_iff`), by a
finite recursion on the word using `List.sections` for the choice of one obligation set per
target.

## The saturation round

`satStep s A` adds, for every rule `⟨p, γ⟩ ↪ {⟨p₁,w₁⟩, …, ⟨pₙ,wₙ⟩}` of the system and every
choice of obligation sets `Tᵢ` with `pᵢ --wᵢ--> Tᵢ`, the edge `p --γ--> T₁ ∪ … ∪ Tₙ`. That
is the saturation rule of the construction. A rule with **no** targets gives the empty
union, hence an edge with an empty obligation set, which accepts anything — matching the
rule's own vacuous reachability.

Obligation sets are canonicalized through `canon` (filter the ambient state list), which
makes them sublists of that list without changing membership, so the edge set stays inside
the finite candidate universe `candidateEdges` whose size is `|states| · |letters| ·
2 ^ |states|`.

`SatClosed s A` says the round adds nothing new *up to membership of the obligation set*;
`Thms.satClosed_of_satStep_subset` derives it from the executable round, and
`Thms.accepts_of_reaches` is the correctness direction proved from it.

## Roots and auxiliary states

The automaton's states are `P ⊕ X`: the control locations of the system on the left — the
*roots* — and auxiliary states, disjoint from them by construction, on the right.
`NoRootTargets` is the standard requirement that the input automaton have no edge leading
*into* a root. It is **not** needed for the direction proved here and is **not** an
invariant of saturation (a rule target with an empty replacement word produces an edge into
a root); it is stated because it is the hypothesis the missing soundness direction needs.
-/

@[expose] public section

namespace Silmaril.Computability.Pds.Saturation

universe u v w

variable {S : Type u} {Γ : Type v}

/-! ## Alternating word automata -/

/-- One transition `source --letter--> targets` of an alternating word automaton: reading
`letter`, every state of `targets` must accept the rest of the word. An empty `targets` is
the vacuous obligation. -/
structure Edge (S : Type u) (Γ : Type v) where
  /-- The state the edge leaves. -/
  source : S
  /-- The letter the edge reads. -/
  letter : Γ
  /-- The obligation set: every one of these states must accept the rest. -/
  targets : List S
  deriving DecidableEq, Repr

/-- An alternating word automaton over the alphabet `Γ`: finitely many edges and a list of
final states, which are the states that accept the empty word. -/
structure Automaton (S : Type u) (Γ : Type v) where
  /-- The edges, as finite data. -/
  edges : List (Edge S Γ)
  /-- The states accepting the empty word. -/
  final : List S
  deriving Repr

/-- `A.Accepts q w`: the state `q` accepts the word `w`, in a finite acceptance tree. -/
inductive Automaton.Accepts (A : Automaton S Γ) : S → List Γ → Prop
  /-- A final state accepts the empty word. -/
  | nil {q : S} (h : q ∈ A.final) : Automaton.Accepts A q []
  /-- An edge out of `q` reading `γ` whose every obligation accepts the rest. With
  `e.targets = []` the obligation is empty. -/
  | cons {q : S} {γ : Γ} {w : List Γ} (e : Edge S Γ) (he : e ∈ A.edges)
      (hsource : e.source = q) (hletter : e.letter = γ)
      (hrest : ∀ s ∈ e.targets, Automaton.Accepts A s w) :
      Automaton.Accepts A q (γ :: w)

/-- Every state of an obligation set accepts the word. -/
def Automaton.AcceptsAll (A : Automaton S Γ) (T : List S) (w : List Γ) : Prop :=
  ∀ q ∈ T, A.Accepts q w

/-! ## Prefix composition

`Leads A q w T` is `q --w--> T`. `LeadsEach` pairs one obligation set with each state of a
list; `Thms.leadsEach_iff_forall₂` shows it is `List.Forall₂`. -/

mutual

/-- `A.Leads q w T`: reading `w` from `q` leaves exactly the obligations `T`. -/
inductive Automaton.Leads (A : Automaton S Γ) : S → List Γ → List S → Prop
  /-- Reading nothing leaves the state itself. -/
  | nil {q : S} : Automaton.Leads A q [] [q]
  /-- One edge, then one obligation set per target, unioned. -/
  | cons {q : S} {γ : Γ} {w : List Γ} (e : Edge S Γ) (he : e ∈ A.edges)
      (hsource : e.source = q) (hletter : e.letter = γ) {parts : List (List S)}
      (hparts : Automaton.LeadsEach A e.targets w parts) :
      Automaton.Leads A q (γ :: w) parts.flatten

/-- `A.LeadsEach qs w parts`: one obligation set per state of `qs`, in order. -/
inductive Automaton.LeadsEach (A : Automaton S Γ) :
    List S → List Γ → List (List S) → Prop
  /-- Nothing to pair. -/
  | nil {w : List Γ} : Automaton.LeadsEach A [] w []
  /-- One state's obligation set, then the rest. -/
  | cons {q : S} {qs : List S} {w : List Γ} {T : List S} {parts : List (List S)}
      (h : Automaton.Leads A q w T) (hs : Automaton.LeadsEach A qs w parts) :
      Automaton.LeadsEach A (q :: qs) w (T :: parts)

end

/-! ## Computing the obligation sets -/

section Executable

variable [DecidableEq S] [DecidableEq Γ]

/-- All obligation sets reading `w` from `q` can lead to: a finite recursion on the word,
choosing one obligation set per target with `List.sections`.
`Thms.mem_leadSets_iff` proves this computes `Leads` exactly. -/
def leadSets (A : Automaton S Γ) : S → List Γ → List (List S)
  | q, [] => [[q]]
  | q, γ :: w =>
      (A.edges.filter fun e => e.source == q && e.letter == γ).flatMap fun e =>
        ((e.targets.map fun s => leadSets A s w).sections).map List.flatten

/-- Executable acceptance: from `q`, reading the word, some edge's whole obligation set must
accept the rest. `Thms.acceptsCheck_eq_true_iff` proves this decides `Automaton.Accepts`. -/
def acceptsCheck (A : Automaton S Γ) : S → List Γ → Bool
  | q, [] => A.final.contains q
  | q, γ :: w =>
      (A.edges.filter fun e => e.source == q && e.letter == γ).any fun e =>
        e.targets.all fun t => acceptsCheck A t w

/-- Canonicalize an obligation set against an ambient state list: keep the states of
`states` that occur in it. The result is a sublist of `states` and has the same members as
`T` whenever `T`'s members all lie in `states`. -/
def canon (states : List S) (T : List S) : List S := states.filter fun q => q ∈ T

/-- The candidate edges over a state list and a letter list: every source, every letter and
every obligation set drawn from the sublists of the states. -/
def candidateEdges (states : List S) (letters : List Γ) : List (Edge S Γ) :=
  states.flatMap fun q => letters.flatMap fun γ => states.sublists.map fun T => ⟨q, γ, T⟩

end Executable

/-! ## The saturation round -/

variable {P : Type u} {X : Type u}

/-- No edge of the automaton leads into a root. This is the standard requirement on the
input automaton of the construction. It is not used by the direction proved here, and it is
not preserved by saturation. -/
def NoRootTargets (A : Automaton (P ⊕ X) Γ) : Prop :=
  ∀ e ∈ A.edges, ∀ q ∈ e.targets, ∃ x, q = Sum.inr x

/-- Every edge of the automaton is drawn from the given states and letters. -/
def Within (states : List (P ⊕ X)) (letters : List Γ) (A : Automaton (P ⊕ X) Γ) : Prop :=
  ∀ e ∈ A.edges, e.source ∈ states ∧ e.letter ∈ letters ∧ ∀ q ∈ e.targets, q ∈ states

section Saturation

variable [DecidableEq P] [DecidableEq X] [DecidableEq Γ]

/-- The edges one saturation round proposes: for each rule and each choice of obligation
sets for its replacement words, the edge from the rule's source reading its popped symbol
into the union of those sets, canonicalized against `states`. A rule with no targets gives
the empty union, hence an edge with an empty obligation set. -/
def satCandidates (states : List (P ⊕ X)) (s : System P Γ)
    (A : Automaton (P ⊕ X) Γ) : List (Edge (P ⊕ X) Γ) :=
  s.rules.flatMap fun r =>
    ((r.targets.map fun tg => leadSets A (Sum.inl tg.location) tg.push).sections).map
      fun parts => ⟨Sum.inl r.source, r.pop, canon states parts.flatten⟩

/-- One executable saturation round. -/
def satStep (states : List (P ⊕ X)) (s : System P Γ) (A : Automaton (P ⊕ X) Γ) :
    Automaton (P ⊕ X) Γ :=
  { A with edges := satCandidates states s A ∪ A.edges }

/-- `n` rounds of saturation. -/
def saturate (states : List (P ⊕ X)) (s : System P Γ) (A : Automaton (P ⊕ X) Γ) :
    Nat → Automaton (P ⊕ X) Γ
  | 0 => A
  | n + 1 => satStep states s (saturate states s A n)

end Saturation

/-- The automaton is saturated for the system: every edge the saturation rule calls for is
already present, up to the membership of its obligation set. -/
def SatClosed (s : System P Γ) (A : Automaton (P ⊕ X) Γ) : Prop :=
  ∀ r ∈ s.rules, ∀ parts : List (List (P ⊕ X)),
    List.Forall₂ (fun tg T => A.Leads (Sum.inl (Target.location tg)) (Target.push tg) T)
      r.targets parts →
    ∃ e ∈ A.edges, e.source = Sum.inl r.source ∧ e.letter = r.pop ∧
      ∀ q, q ∈ e.targets ↔ q ∈ parts.flatten

/-- The configuration set an automaton denotes: the control location is read as a root and
the stack as the word. -/
def configSet (A : Automaton (P ⊕ X) Γ) (c : Config P Γ) : Prop :=
  A.Accepts (Sum.inl c.location) c.stack

end Silmaril.Computability.Pds.Saturation
