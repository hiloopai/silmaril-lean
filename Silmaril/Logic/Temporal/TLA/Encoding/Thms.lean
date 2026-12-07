module

public import Silmaril.Logic.Temporal.TLA.Encoding.Defs
public import Silmaril.Logic.Temporal.TLA.Kernel.Thms
import Silmaril.Proofs.Logic.Temporal.TLA.Encoding

/-! # Agreement from checked tables, and what it transports

A client with a finite reference state type uses `Agreement.of_tables`: the
kernel decides the imported `initials` and `transitions` over a `Bounded`
domain that lists a code for every reference state, and the client proves
that the reference relations are membership in those tables.

`Agreement` alone gives `reachable_enc`: every reference-reachable state is
encoded by an imported-reachable state. The converse, `reachable_iff`, and
`invariant_iff` also need `Closed`.

`Agreement.bracket` adds whole-state stuttering on both sides when the
observation determines the kernel state and the encoding is injective;
`reachable_stutter` says stuttering adds no reachable states.

## Behaviors

For infinite behaviors of `Init /\ [][Next]_e` (`TLA.Formula.Sat` at time
`0`, over the whole kernel state space):

* `Agreement.sat_map_iff`: with `ObservationAgreement`, the encoding of a
  reference behavior satisfies the imported formula iff the reference
  behavior satisfies `Init /\ [][Next]_view`. No closure is needed.
* `Agreement.sat_iff`: adding `BracketClosed`, the kernel behaviors satisfying
  the imported formula are exactly the encodings of reference behaviors;
  `sat_iff_existsUnique` adds that an injective encoding lifts them uniquely,
  and `refines_enc`/`refines_decode` state both directions as
  `General.Refines`.
* `Agreement.sat_iff_full`: for an observation that determines the kernel
  state, `ObservationAgreement` (with `view := id`) and `BracketClosed` follow
  from injectivity and `Closed`. For a partial observation they must be
  proved: closure of the raw step does not cover stuttering moves.
* `AngleAgreement.weakFair_map_iff`/`strongFair_map_iff` transport `WF`/`SF`
  of an auxiliary action along encoded behaviors. `AngleAgreement.of_closed`
  derives agreement of enabledness from agreement of angle steps between
  encoded states together with closure of those angle steps.
-/

public section

namespace Silmaril.Logic.Temporal.TLA

open Silmaril.Proofs.Logic.Temporal.TLA

/-- Stuttering steps reach no new states. -/
theorem reachable_stutter {T : Type} (init : StatePred T) (next : Action T) (s : T) :
    Reachable init (fun s t => next s t ∨ s = t) s ↔ Reachable init next s :=
  Encoding.reachable_stutter init next s

namespace Kernel

variable {Γ : Scope} {S Node : Type} {ρ : RigidEnv Γ} {initial : StatePredicate Γ}
  {step : StepPredicate Γ} {enc : S → State Γ} {init : TLA.StatePred S} {next : TLA.Action S}

/-- `Agreement` from exhaustive tables. `code` lists every reference state in
`domain`, whose valuation of that code is the encoding. The two table
equations are the kernel-decided part; `init_mem` and `next_mem` relate the
reference system to the tables. -/
theorem Agreement.of_tables (domain : Bounded Γ Node) (code : S → Node)
    (complete : ∀ s, code s ∈ domain.states)
    (valuation_code : ∀ s, domain.valuation (code s) = enc s)
    {initTable : List Node} {stepTable : List (Node × Node)}
    (initials_eq : domain.initials ρ initial = initTable)
    (transitions_eq : domain.transitions ρ step = stepTable)
    (init_mem : ∀ s, init s ↔ code s ∈ initTable)
    (next_mem : ∀ s t, next s t ↔ (code s, code t) ∈ stepTable) :
    Agreement ρ initial step enc init next :=
  Encoding.agreement_of_tables domain code complete valuation_code initials_eq transitions_eq
    init_mem next_mem

/-- Every reference-reachable state is encoded by an imported-reachable state.
This direction needs no closure. -/
theorem Agreement.reachable_enc (h : Agreement ρ initial step enc init next) {s : S}
    (hs : Reachable init next s) :
    Reachable (initial.toStatePred.eval ρ) (step.toAction ρ) (enc s) :=
  Encoding.reachable_enc h hs

/-- With closure, the imported-reachable states are exactly the encoded
reference-reachable states. -/
theorem Agreement.reachable_iff (h : Agreement ρ initial step enc init next)
    (closed : Closed ρ initial step enc) (σ : State Γ) :
    Reachable (initial.toStatePred.eval ρ) (step.toAction ρ) σ ↔
      ∃ s, Reachable init next s ∧ enc s = σ :=
  Encoding.reachable_iff h closed σ

/-- With closure, a kernel state invariant holds on the imported-reachable
states iff it holds at the encoding of every reference-reachable state. -/
theorem Agreement.invariant_iff (h : Agreement ρ initial step enc init next)
    (closed : Closed ρ initial step enc) (inv : State Γ → Prop) :
    (∀ σ, Reachable (initial.toStatePred.eval ρ) (step.toAction ρ) σ → inv σ) ↔
      ∀ s, Reachable init next s → inv (enc s) :=
  Encoding.invariant_iff h closed inv

/-- A reference invariant, carried to every imported-reachable state. -/
theorem Agreement.invariant (h : Agreement ρ initial step enc init next)
    (closed : Closed ρ initial step enc) {inv : S → Prop}
    (hinv : ∀ s, Reachable init next s → inv s) {σ : State Γ}
    (hσ : Reachable (initial.toStatePred.eval ρ) (step.toAction ρ) σ) :
    ∃ s, enc s = σ ∧ inv s :=
  ((h.invariant_iff closed fun σ => ∃ s, enc s = σ ∧ inv s).2
    fun s hs => ⟨s, rfl, hinv s hs⟩) σ hσ

/-- `[step]_observe` for a full observation is the reference step or a
reference stutter. -/
theorem Agreement.bracket {X : Type} [DecidableEq X] (h : Agreement ρ initial step enc init next)
    (injective : Function.Injective enc) (observe : StateExpr Γ X)
    (full : ∀ ⦃σ τ⦄, observe ρ σ = observe ρ τ → σ = τ) :
    Agreement ρ initial (step.bracket observe) enc init (fun s t => next s t ∨ s = t) :=
  Encoding.agreement_bracket h injective observe full

/-- Whole-state stuttering stays on encoded states. -/
theorem Closed.bracket {X : Type} [DecidableEq X] (closed : Closed ρ initial step enc)
    (observe : StateExpr Γ X) (full : ∀ ⦃σ τ⦄, observe ρ σ = observe ρ τ → σ = τ) :
    Closed ρ initial (step.bracket observe) enc :=
  Encoding.closed_bracket closed observe full

/-! ## Behaviors of `Init /\ [][Next]_e` -/

section Behaviors

variable {X V : Type} {observe : StateExpr Γ X} {view : S → V}

/-- The encoding of a reference behavior satisfies the imported
`Init /\ [][Next]_observe` iff the reference behavior satisfies
`Init /\ [][Next]_view`. -/
theorem Agreement.sat_map_iff (h : Agreement ρ initial step enc init next)
    (hobs : ObservationAgreement ρ observe enc view) (τ : Behavior S) :
    (Formula.conj (.state (initial.toStatePred.eval ρ))
        (.alwaysBracket (step.toAction ρ) (observe ρ))).Sat (τ.map enc) ↔
      (Formula.conj (.state init) (.alwaysBracket next view)).Sat τ :=
  Encoding.sat_map_iff h hobs τ

/-- Every kernel behavior of the imported formula stays on encoded states. -/
theorem BracketClosed.encoded (closed : BracketClosed ρ initial step observe enc)
    {σ : Behavior (State Γ)}
    (hσ : (Formula.conj (.state (initial.toStatePred.eval ρ))
        (.alwaysBracket (step.toAction ρ) (observe ρ))).Sat σ) (j : Nat) :
    ∃ s, enc s = σ j :=
  Encoding.encoded_of_sat closed hσ j

/-- The kernel behaviors of the imported `Init /\ [][Next]_observe` are
exactly the encodings of reference behaviors of `Init /\ [][Next]_view`. -/
theorem Agreement.sat_iff (h : Agreement ρ initial step enc init next)
    (hobs : ObservationAgreement ρ observe enc view)
    (closed : BracketClosed ρ initial step observe enc) (σ : Behavior (State Γ)) :
    (Formula.conj (.state (initial.toStatePred.eval ρ))
        (.alwaysBracket (step.toAction ρ) (observe ρ))).Sat σ ↔
      ∃ τ : Behavior S, τ.map enc = σ ∧
        (Formula.conj (.state init) (.alwaysBracket next view)).Sat τ :=
  Encoding.sat_iff h hobs closed σ

/-- Through an injective encoding the reference behavior is unique: it is
the only behavior whose encoding is `σ`. -/
theorem Agreement.sat_iff_existsUnique (h : Agreement ρ initial step enc init next)
    (hobs : ObservationAgreement ρ observe enc view)
    (closed : BracketClosed ρ initial step observe enc) (injective : Function.Injective enc)
    (σ : Behavior (State Γ)) :
    (Formula.conj (.state (initial.toStatePred.eval ρ))
        (.alwaysBracket (step.toAction ρ) (observe ρ))).Sat σ ↔
      ∃ τ : Behavior S, (τ.map enc = σ ∧
        (Formula.conj (.state init) (.alwaysBracket next view)).Sat τ) ∧
        ∀ τ' : Behavior S, τ'.map enc = σ → τ' = τ :=
  Encoding.sat_iff_existsUnique h hobs closed injective σ

/-- Encoding refines reference behaviors into imported behaviors. -/
theorem Agreement.refines_enc (h : Agreement ρ initial step enc init next)
    (hobs : ObservationAgreement ρ observe enc view) :
    General.Refines (Formula.conj (.state init) (.alwaysBracket next view)).Sat enc
      (Formula.conj (.state (initial.toStatePred.eval ρ))
        (.alwaysBracket (step.toAction ρ) (observe ρ))).Sat :=
  fun τ hτ => (h.sat_map_iff hobs τ).2 hτ

/-- A left inverse of the encoding refines imported behaviors into reference
behaviors. This direction needs `BracketClosed`. -/
theorem Agreement.refines_decode (h : Agreement ρ initial step enc init next)
    (hobs : ObservationAgreement ρ observe enc view)
    (closed : BracketClosed ρ initial step observe enc) {decode : State Γ → S}
    (left : ∀ s, decode (enc s) = s) :
    General.Refines (Formula.conj (.state (initial.toStatePred.eval ρ))
        (.alwaysBracket (step.toAction ρ) (observe ρ))).Sat decode
      (Formula.conj (.state init) (.alwaysBracket next view)).Sat :=
  Encoding.refines_decode h hobs closed left

/-- An observation that determines the kernel state, through an injective
encoding, changes exactly when the reference state changes. -/
theorem ObservationAgreement.of_full (injective : Function.Injective enc)
    (full : ∀ ⦃σ τ⦄, observe ρ σ = observe ρ τ → σ = τ) :
    ObservationAgreement ρ observe enc (id : S → S) :=
  Encoding.observationAgreement_full injective full

/-- For an observation that determines the kernel state, closure of the raw
step gives closure of the bracket. A partial observation needs
`BracketClosed` directly. -/
theorem Closed.bracketClosed (closed : Closed ρ initial step enc)
    (full : ∀ ⦃σ τ⦄, observe ρ σ = observe ρ τ → σ = τ) :
    BracketClosed ρ initial step observe enc :=
  Encoding.bracketClosed_full closed full

/-- The full-observation specialization: from `Agreement`, `Closed` and an
injective encoding, the imported `Init /\ [][Next]_observe` has exactly the
encodings of reference behaviors of `Init /\ [][Next]_id`, whose bracket is
the reference step or whole-state stuttering. -/
theorem Agreement.sat_iff_full (h : Agreement ρ initial step enc init next)
    (closed : Closed ρ initial step enc) (injective : Function.Injective enc)
    (full : ∀ ⦃σ τ⦄, observe ρ σ = observe ρ τ → σ = τ) (σ : Behavior (State Γ)) :
    (Formula.conj (.state (initial.toStatePred.eval ρ))
        (.alwaysBracket (step.toAction ρ) (observe ρ))).Sat σ ↔
      ∃ τ : Behavior S, τ.map enc = σ ∧
        (Formula.conj (.state init) (.alwaysBracket next (id : S → S))).Sat τ :=
  h.sat_iff (.of_full injective full) (closed.bracketClosed full) σ

end Behaviors

/-! ## Fairness of an auxiliary action -/

section Fairness

variable {X V : Type} {A : StepPredicate Γ} {observe : StateExpr Γ X} {a : TLA.Action S}
  {view : S → V}

/-- Enabledness agrees once every `⟨A⟩_observe` successor of an encoded state
is encoded. Without that closure, a kernel witness may be unencoded. -/
theorem AngleAgreement.of_closed
    (angle_iff : ∀ s t, (A.toAction ρ).angle (observe ρ) (enc s) (enc t) ↔ a.angle view s t)
    (closed : ∀ s τ, (A.toAction ρ).angle (observe ρ) (enc s) τ → ∃ t, enc t = τ) :
    AngleAgreement ρ A observe enc a view :=
  Encoding.angleAgreement_of_closed angle_iff closed

/-- `WF` of the imported action along an encoded behavior is `WF` of the
reference action along the reference behavior. -/
theorem AngleAgreement.weakFair_map_iff (h : AngleAgreement ρ A observe enc a view)
    (τ : Behavior S) :
    (Formula.weakFair (A.toAction ρ) (observe ρ)).Sat (τ.map enc) ↔
      (Formula.weakFair a view).Sat τ :=
  Encoding.weakFair_map_iff h τ

/-- `SF` of the imported action along an encoded behavior is `SF` of the
reference action along the reference behavior. -/
theorem AngleAgreement.strongFair_map_iff (h : AngleAgreement ρ A observe enc a view)
    (τ : Behavior S) :
    (Formula.strongFair (A.toAction ρ) (observe ρ)).Sat (τ.map enc) ↔
      (Formula.strongFair a view).Sat τ :=
  Encoding.strongFair_map_iff h τ

end Fairness

end Kernel

end Silmaril.Logic.Temporal.TLA
