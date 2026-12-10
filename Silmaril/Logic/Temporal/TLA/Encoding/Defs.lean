module

public import Silmaril.Logic.Temporal.TLA.Kernel.Defs

/-! # Imported kernel systems against a typed reference system

A client relates an imported pair (`initial`, `step`) of kernel predicates to
a reference system (`init`, `next`) over a Lean type `S`, through an encoding
`enc : S → Kernel.State Γ`.

* `Agreement` holds on the image of `enc` only: it says nothing about kernel
  states that encode no reference state.
* `Closed` says the imported formulas never leave that image. It is a separate
  hypothesis, because an import can agree on the image and still have initial
  states or steps outside it.

`Thms` derives `Agreement` from exhaustively checked `Kernel.Bounded` tables
and, from both hypotheses together, transports reachability and state
invariants. See `docs/projects/logic/tla-quint-import.md`.

For behaviors of `Init /\ [][Next]_e` three more facts enter, each stated
separately because none follows from the others:

* `ObservationAgreement`: on encoded states, the imported observation `e`
  changes exactly when a reference view changes.
* `BracketClosed`: every `[Next]_e` successor of an encoded state is encoded.
  This includes the steps that only keep `e` unchanged. For a partial `e`,
  `Closed` (closure of the raw step) does not imply it: a move that keeps `e`
  may change an unobserved coordinate to a value that encodes nothing.
* `AngleAgreement`: for an auxiliary action under `WF`/`SF`, its `⟨A⟩_e` steps
  and their enabledness agree on encoded states. Enabledness quantifies over
  all kernel successors, so an enabling witness may be unencoded; agreement of
  steps between encoded states alone does not determine it.
-/

@[expose] public section

namespace Silmaril.Logic.Temporal.TLA

universe u

/-- States reachable from `init` by finitely many `next` steps. -/
inductive Reachable {S : Type u} (init : StatePred S) (next : Action S) : S → Prop
  | init {s : S} : init s → Reachable init next s
  | step {s t : S} : Reachable init next s → next s t → Reachable init next t

namespace Kernel

variable {Γ : Scope} {S : Type}

/-- On encoded states, the imported predicates at rigid environment `ρ` are
exactly the reference initial states and steps. -/
structure Agreement (ρ : RigidEnv Γ) (initial : StatePredicate Γ) (step : StepPredicate Γ)
    (enc : S → State Γ) (init : TLA.StatePred S) (next : TLA.Action S) : Prop where
  init_iff : ∀ s, init s ↔ initial.toStatePred.eval ρ (enc s)
  step_iff : ∀ s t, next s t ↔ step.toAction ρ (enc s) (enc t)

/-- The imported initial states, and the imported successors of encoded states,
are encoded states. -/
structure Closed (ρ : RigidEnv Γ) (initial : StatePredicate Γ) (step : StepPredicate Γ)
    (enc : S → State Γ) : Prop where
  init : ∀ σ, initial.toStatePred.eval ρ σ → ∃ s, enc s = σ
  step : ∀ s τ, step.toAction ρ (enc s) τ → ∃ t, enc t = τ

/-- On encoded states, the imported observation is unchanged exactly when the
reference view is unchanged. -/
structure ObservationAgreement {X V : Type} (ρ : RigidEnv Γ) (observe : StateExpr Γ X)
    (enc : S → State Γ) (view : S → V) : Prop where
  unchanged_iff : ∀ s t, observe ρ (enc t) = observe ρ (enc s) ↔ view t = view s

/-- The imported initial states, and every `[step]_observe` successor of an
encoded state, are encoded. Unlike `Closed`, this covers the successors that
only preserve `observe`. -/
structure BracketClosed {X : Type} (ρ : RigidEnv Γ) (initial : StatePredicate Γ)
    (step : StepPredicate Γ) (observe : StateExpr Γ X) (enc : S → State Γ) : Prop where
  init : ∀ σ, initial.toStatePred.eval ρ σ → ∃ s, enc s = σ
  step : ∀ s τ, (step.toAction ρ).bracket (observe ρ) (enc s) τ → ∃ t, enc t = τ

/-- An imported auxiliary action `A` and a reference action `a` have the same
`⟨A⟩_observe` / `⟨a⟩_view` steps between encoded states, and the same
enabledness of those steps at encoded states. `enabled_iff` is a separate
field: kernel enabledness may be witnessed by an unencoded successor
(`AngleAgreement.of_closed` derives it from closure of the angle steps). -/
structure AngleAgreement {X V : Type} (ρ : RigidEnv Γ) (A : StepPredicate Γ)
    (observe : StateExpr Γ X) (enc : S → State Γ) (a : TLA.Action S) (view : S → V) : Prop where
  angle_iff : ∀ s t, (A.toAction ρ).angle (observe ρ) (enc s) (enc t) ↔ a.angle view s t
  enabled_iff : ∀ s, ((A.toAction ρ).angle (observe ρ)).enabled (enc s) ↔ (a.angle view).enabled s

end Kernel

end Silmaril.Logic.Temporal.TLA
