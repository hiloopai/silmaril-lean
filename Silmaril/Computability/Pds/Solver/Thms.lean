module

public import Silmaril.Computability.Pds.Solver.Defs
import Silmaril.Proofs.Computability.Pds.Solver

public section

namespace Silmaril.Computability.Pds.Solver

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Saturation
open Silmaril.Computability.Pds.Obligation

universe u v

variable {S : Type u} {Γ : Type v}

/-! ## Congruence in the edge set

The solver reads the automaton only through **which** edges and final states it has. These
two lemmas are what lets the optimized round — which builds its candidate list in another
order — stand in for the specification round everywhere. No statement below claims list
equality. -/

/-- `Leads` depends only on edge membership. -/
theorem leads_congr {A B : Automaton S Γ} (h : ∀ e, e ∈ A.edges ↔ e ∈ B.edges)
    (w : List Γ) (q : S) (T : List S) : A.Leads q w T ↔ B.Leads q w T :=
  Proofs.Computability.Pds.Solver.leads_congr h w q T

/-- Acceptance depends only on edge and final-state membership. -/
theorem accepts_congr {A B : Automaton S Γ} (hedges : ∀ e, e ∈ A.edges ↔ e ∈ B.edges)
    (hfinal : ∀ q, q ∈ A.final ↔ q ∈ B.final) {q : S} {w : List Γ} :
    A.Accepts q w ↔ B.Accepts q w :=
  Proofs.Computability.Pds.Solver.accepts_congr hedges hfinal

/-! ## Acceptance, one Boolean per state per suffix -/

section Accept

variable [DecidableEq S] [DecidableEq Γ]

omit [DecidableEq Γ] in
theorem boolLookup_map {states : List S} {f : S → Bool} {q : S} (hq : q ∈ states) :
    boolLookup (states.map fun x => (x, f x)) q = f q :=
  Proofs.Computability.Pds.Solver.boolLookup_map hq

/-- **The tabulated check decides acceptance.** One Boolean per state per suffix of the
word, each layer read off the previous one: no recursion into the obligations, so no
branching tree over the word. The hypothesis is the standing covering invariant that every
obligation lies in the state list. -/
theorem acceptsCheckDp_eq_true_iff {states : List S} {A : Automaton S Γ}
    (hstates : ∀ e ∈ A.edges, ∀ q ∈ e.targets, q ∈ states) (w : List Γ) (q : S)
    (hq : q ∈ states) : acceptsCheckDp states A q w = true ↔ A.Accepts q w :=
  Proofs.Computability.Pds.Solver.acceptsCheckDp_eq_true_iff hstates w q hq

/-- **The tabulated check agrees with the specification check**, Boolean for Boolean. -/
theorem acceptsCheckDp_eq_acceptsCheck {states : List S} {A : Automaton S Γ}
    (hstates : ∀ e ∈ A.edges, ∀ q ∈ e.targets, q ∈ states) (w : List Γ) (q : S)
    (hq : q ∈ states) : acceptsCheckDp states A q w = acceptsCheck A q w :=
  Proofs.Computability.Pds.Solver.acceptsCheckDp_eq_acceptsCheck hstates w q hq

end Accept

/-! ## The optimized rounds -/

variable {P : Type u} {X : Type u}

section Rounds

variable [DecidableEq P] [DecidableEq X] [DecidableEq Γ]

theorem edges_subset_satStepDp {states : List (P ⊕ X)} {s : System P Γ}
    {A : Automaton (P ⊕ X) Γ} : ∀ e ∈ A.edges, e ∈ (satStepDp states s A).edges :=
  Proofs.Computability.Pds.Solver.edges_subset_satStepDp

theorem satStepDp_nodup {states : List (P ⊕ X)} {s : System P Γ}
    {A : Automaton (P ⊕ X) Γ} (h : A.edges.Nodup) : (satStepDp states s A).edges.Nodup :=
  Proofs.Computability.Pds.Solver.satStepDp_nodup h

/-- The optimized round's candidates are drawn from the same finite universe as the
specification round's. -/
theorem satStepDp_subset_candidateEdges {states : List (P ⊕ X)} {letters : List Γ}
    {s : System P Γ} {A : Automaton (P ⊕ X) Γ}
    (hA : ∀ e ∈ A.edges, e ∈ candidateEdges states letters)
    (hsource : ∀ r ∈ s.rules, (Sum.inl r.source : P ⊕ X) ∈ states)
    (hpop : ∀ r ∈ s.rules, r.pop ∈ letters) :
    ∀ e ∈ (satStepDp states s A).edges, e ∈ candidateEdges states letters :=
  Proofs.Computability.Pds.Solver.satStepDp_subset_candidateEdges hA hsource hpop

/-- **The specification round depends only on edge membership.** -/
theorem mem_satStep_congr {states : List (P ⊕ X)} {s : System P Γ}
    {A B : Automaton (P ⊕ X) Γ} (hAB : ∀ e, e ∈ A.edges ↔ e ∈ B.edges)
    (e : Edge (P ⊕ X) Γ) :
    e ∈ (satStep states s A).edges ↔ e ∈ (satStep states s B).edges :=
  Proofs.Computability.Pds.Solver.mem_satStep_congr hAB e

theorem mem_saturate_congr {states : List (P ⊕ X)} {s : System P Γ}
    {A B : Automaton (P ⊕ X) Γ} (hAB : ∀ e, e ∈ A.edges ↔ e ∈ B.edges) (n : Nat)
    (e : Edge (P ⊕ X) Γ) :
    e ∈ (saturate states s A n).edges ↔ e ∈ (saturate states s B n).edges :=
  Proofs.Computability.Pds.Solver.mem_saturate_congr hAB n e

theorem final_saturateDp {states : List (P ⊕ X)} {s : System P Γ}
    {A : Automaton (P ⊕ X) Γ} (n : Nat) : (saturateDp states s A n).final = A.final :=
  Proofs.Computability.Pds.Solver.final_saturateDp n

theorem edges_subset_saturateDp {states : List (P ⊕ X)} {s : System P Γ}
    {A : Automaton (P ⊕ X) Γ} (n : Nat) :
    ∀ e ∈ A.edges, e ∈ (saturateDp states s A n).edges :=
  Proofs.Computability.Pds.Solver.edges_subset_saturateDp n

theorem saturateDp_nodup {states : List (P ⊕ X)} {s : System P Γ}
    {A : Automaton (P ⊕ X) Γ} (h : A.edges.Nodup) (n : Nat) :
    (saturateDp states s A n).edges.Nodup :=
  Proofs.Computability.Pds.Solver.saturateDp_nodup h n

theorem saturateDp_subset_candidateEdges {states : List (P ⊕ X)} {letters : List Γ}
    {s : System P Γ} {A : Automaton (P ⊕ X) Γ}
    (hA : ∀ e ∈ A.edges, e ∈ candidateEdges states letters)
    (hsource : ∀ r ∈ s.rules, (Sum.inl r.source : P ⊕ X) ∈ states)
    (hpop : ∀ r ∈ s.rules, r.pop ∈ letters) (n : Nat) :
    ∀ e ∈ (saturateDp states s A n).edges, e ∈ candidateEdges states letters :=
  Proofs.Computability.Pds.Solver.saturateDp_subset_candidateEdges hA hsource hpop n

/-- **The covering invariant is preserved by the optimized rounds.** Every obligation of
every edge stays in the state list, which is exactly what the obligation-set dynamic
program's semantics assumes — so the optimized round may be iterated. -/
theorem targets_states_saturateDp {states : List (P ⊕ X)} {letters : List Γ}
    {s : System P Γ} {A : Automaton (P ⊕ X) Γ}
    (hA : ∀ e ∈ A.edges, e ∈ candidateEdges states letters)
    (hsource : ∀ r ∈ s.rules, (Sum.inl r.source : P ⊕ X) ∈ states)
    (hpop : ∀ r ∈ s.rules, r.pop ∈ letters) (n : Nat) :
    ∀ e ∈ (saturateDp states s A n).edges, ∀ q ∈ e.targets, q ∈ states :=
  Proofs.Computability.Pds.Solver.targets_states_saturateDp (letters := letters) hA hsource
    hpop n

/-- **The optimized rounds compute the specification's rounds, up to edge membership.**
This is the fixed-point transfer: every statement about `Saturation.saturate` that is
phrased by membership — `SatClosed`, the stability check, acceptance — holds of
`saturateDp` as well. List order is not claimed and does not hold. -/
theorem mem_saturateDp_iff {states : List (P ⊕ X)} {letters : List Γ} {s : System P Γ}
    {A : Automaton (P ⊕ X) Γ}
    (hA : ∀ e ∈ A.edges, e ∈ candidateEdges states letters)
    (hsource : ∀ r ∈ s.rules, (Sum.inl r.source : P ⊕ X) ∈ states)
    (hpop : ∀ r ∈ s.rules, r.pop ∈ letters)
    (hroots : ∀ r ∈ s.rules, ∀ tg ∈ r.targets, (Sum.inl tg.location : P ⊕ X) ∈ states)
    (n : Nat) (e : Edge (P ⊕ X) Γ) :
    e ∈ (saturateDp states s A n).edges ↔ e ∈ (saturate states s A n).edges :=
  Proofs.Computability.Pds.Solver.mem_saturateDp_iff (letters := letters) hA hsource hpop
    hroots n e

/-! ### The early-stop loop -/

theorem satStableDp_eq_true_iff {states : List (P ⊕ X)} {s : System P Γ}
    {A : Automaton (P ⊕ X) Γ} :
    satStableDp states s A = true ↔ ∀ e ∈ (satStepDp states s A).edges, e ∈ A.edges :=
  Proofs.Computability.Pds.Solver.satStableDp_eq_true_iff

theorem saturateFix_succ {states : List (P ⊕ X)} {s : System P Γ}
    {A : Automaton (P ⊕ X) Γ} {n : Nat} :
    saturateFix states s A (n + 1) =
      if satStableDp states s A then A
      else saturateFix states s (satStepDp states s A) n :=
  Proofs.Computability.Pds.Solver.saturateFix_succ

theorem final_saturateFix {states : List (P ⊕ X)} {s : System P Γ} (n : Nat)
    (A : Automaton (P ⊕ X) Γ) : (saturateFix states s A n).final = A.final :=
  Proofs.Computability.Pds.Solver.final_saturateFix n A

/-- **The early-stop loop's output is one of the specification's rounds**, up to edge
membership, at a round number within the fuel. The solver's soundness is a statement about
automata reached by rounds from the input automaton — stability alone would not exclude a
spurious edge — so this identification is what carries it to the loop. -/
theorem exists_mem_saturateFix_iff {states : List (P ⊕ X)} {letters : List Γ}
    {s : System P Γ}
    (hsource : ∀ r ∈ s.rules, (Sum.inl r.source : P ⊕ X) ∈ states)
    (hpop : ∀ r ∈ s.rules, r.pop ∈ letters)
    (hroots : ∀ r ∈ s.rules, ∀ tg ∈ r.targets, (Sum.inl tg.location : P ⊕ X) ∈ states)
    (n : Nat) (A : Automaton (P ⊕ X) Γ)
    (hA : ∀ e ∈ A.edges, e ∈ candidateEdges states letters) :
    ∃ k ≤ n, ∀ e : Edge (P ⊕ X) Γ,
      e ∈ (saturateFix states s A n).edges ↔ e ∈ (saturate states s A k).edges :=
  Proofs.Computability.Pds.Solver.exists_mem_saturateFix_iff (letters := letters) hsource
    hpop hroots n A hA

/-- **The fuel `fixFuel` always suffices**: the loop's output is stable at it. Every step
that does not stop adds an edge to a deduplicated list of candidates, so the loop cannot run
past the candidate count. The number is astronomically large; the point is that the loop
stops at the first round that adds nothing, so this bounds the iterations it *may* take
rather than the ones it does. -/
theorem satStableDp_saturateFix_fixFuel {states : List (P ⊕ X)} {letters : List Γ}
    {s : System P Γ} {A : Automaton (P ⊕ X) Γ} (hnodup : A.edges.Nodup)
    (hA : ∀ e ∈ A.edges, e ∈ candidateEdges states letters)
    (hsource : ∀ r ∈ s.rules, (Sum.inl r.source : P ⊕ X) ∈ states)
    (hpop : ∀ r ∈ s.rules, r.pop ∈ letters) :
    satStableDp states s (saturateFix states s A (fixFuel states letters)) = true :=
  Proofs.Computability.Pds.Solver.satStableDp_saturateFix_fixFuel (letters := letters)
    hnodup hA hsource hpop

end Rounds

/-! ## The decision procedure on the optimized path -/

section Decision

variable [DecidableEq P] [DecidableEq X] [DecidableEq Γ]

/-- **Reachability is decided by the optimized rounds and the tabulated check**, under the
relativized hypotheses of [the solver](../Saturation/Thms.lean) together with a stability
check on the optimized round. -/
theorem reaches_iff_acceptsCheckDp_dom_of_stable {states : List (P ⊕ X)} {letters : List Γ}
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
    {n : Nat} (hstable : satStableDp states s (saturateDp states s A₀ n) = true)
    {c : Config P Γ} (hc : Dom (Sum.inl c.location))
    (hcs : (Sum.inl c.location : P ⊕ X) ∈ states) :
    acceptsCheckDp states (saturateDp states s A₀ n) (Sum.inl c.location) c.stack = true ↔
      s.Reaches tgt c :=
  Proofs.Computability.Pds.Solver.reaches_iff_acceptsCheckDp_dom_of_stable
    (letters := letters) hroot hdenote hdenote' hsrc hfin hA hsource hpop hroots hdomRule
    hstable hc hcs

/-- **Reachability is decided by the early-stop loop and the tabulated check.** The
stability check is the loop's own Boolean, so `decide` discharges it for a concrete
system. -/
theorem reaches_iff_acceptsCheckDp_fix_dom {states : List (P ⊕ X)} {letters : List Γ}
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
    {fuel : Nat} (hstable : satStableDp states s (saturateFix states s A₀ fuel) = true)
    {c : Config P Γ} (hc : Dom (Sum.inl c.location))
    (hcs : (Sum.inl c.location : P ⊕ X) ∈ states) :
    acceptsCheckDp states (saturateFix states s A₀ fuel) (Sum.inl c.location) c.stack
        = true ↔
      s.Reaches tgt c :=
  Proofs.Computability.Pds.Solver.reaches_iff_acceptsCheckDp_fix_dom (letters := letters)
    hroot hdenote hdenote' hsrc hfin hA hsource hpop hroots hdomRule hstable hc hcs

/-- **The same with no stability witness, at the fuel that always suffices.** -/
theorem reaches_iff_acceptsCheckDp_fix_dom_of_fixFuel {states : List (P ⊕ X)}
    {letters : List Γ} {s : System P Γ} {tgt : Config P Γ → Prop}
    {A₀ : Automaton (P ⊕ X) Γ} {Dom : (P ⊕ X) → Prop} (hnodup : A₀.edges.Nodup)
    (hroot : NoRootTargets A₀)
    (hdenote : ∀ p : P, Dom (Sum.inl p) → ∀ β, A₀.Accepts (Sum.inl p) β → tgt ⟨p, β⟩)
    (hdenote' : ∀ c, Dom (Sum.inl c.location) → tgt c → configSet A₀ c)
    (hsrc : ∀ e ∈ A₀.edges, Dom e.source) (hfin : ∀ q ∈ A₀.final, Dom q)
    (hA : ∀ e ∈ A₀.edges, e ∈ candidateEdges states letters)
    (hsource : ∀ r ∈ s.rules, (Sum.inl r.source : P ⊕ X) ∈ states)
    (hpop : ∀ r ∈ s.rules, r.pop ∈ letters)
    (hroots : ∀ r ∈ s.rules, ∀ tg ∈ r.targets, (Sum.inl tg.location : P ⊕ X) ∈ states)
    (hdomRule : ∀ r ∈ s.rules, ∀ tg ∈ r.targets, Dom (Sum.inl (Target.location tg)))
    {c : Config P Γ} (hc : Dom (Sum.inl c.location))
    (hcs : (Sum.inl c.location : P ⊕ X) ∈ states) :
    acceptsCheckDp states (saturateFix states s A₀ (fixFuel states letters))
        (Sum.inl c.location) c.stack = true ↔
      s.Reaches tgt c :=
  Proofs.Computability.Pds.Solver.reaches_iff_acceptsCheckDp_fix_dom_of_fixFuel
    (letters := letters) hnodup hroot hdenote hdenote' hsrc hfin hA hsource hpop hroots
    hdomRule hc hcs

end Decision

end Silmaril.Computability.Pds.Solver
