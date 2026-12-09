module

public import Silmaril.Logic.Temporal.TLA.Encoding.Defs
import Silmaril.Logic.Temporal.TLA.Kernel.Thms
import Silmaril.Logic.Temporal.TLA.Thms

public section

namespace Silmaril.Proofs.Logic.Temporal.TLA.Encoding

open Silmaril.Logic.Temporal.TLA
open Silmaril.Logic.Temporal.TLA.Kernel

variable {Γ : Scope} {S Node : Type} {ρ : RigidEnv Γ} {initial : StatePredicate Γ}
  {step : StepPredicate Γ} {enc : S → State Γ} {init : StatePred S} {next : Action S}

theorem agreement_of_tables (domain : Bounded Γ Node) (code : S → Node)
    (complete : ∀ s, code s ∈ domain.states)
    (valuation_code : ∀ s, domain.valuation (code s) = enc s)
    {initTable : List Node} {stepTable : List (Node × Node)}
    (initials_eq : domain.initials ρ initial = initTable)
    (transitions_eq : domain.transitions ρ step = stepTable)
    (init_mem : ∀ s, init s ↔ code s ∈ initTable)
    (next_mem : ∀ s t, next s t ↔ (code s, code t) ∈ stepTable) :
    Agreement ρ initial step enc init next where
  init_iff s := by
    rw [init_mem, ← initials_eq, Bounded.mem_initials, valuation_code]
    simp only [complete, true_and]
  step_iff s t := by
    rw [next_mem, ← transitions_eq, Bounded.mem_transitions, valuation_code, valuation_code]
    simp only [complete, true_and]

theorem reachable_enc (h : Agreement ρ initial step enc init next) {s : S}
    (hs : Reachable init next s) :
    Reachable (initial.toStatePred.eval ρ) (step.toAction ρ) (enc s) := by
  induction hs with
  | init hs => exact .init ((h.init_iff _).1 hs)
  | step _ hst ih => exact ih.step ((h.step_iff _ _).1 hst)

theorem reachable_iff (h : Agreement ρ initial step enc init next)
    (closed : Closed ρ initial step enc) (σ : State Γ) :
    Reachable (initial.toStatePred.eval ρ) (step.toAction ρ) σ ↔
      ∃ s, Reachable init next s ∧ enc s = σ := by
  constructor
  · intro hσ
    induction hσ with
    | init hσ =>
      obtain ⟨s, rfl⟩ := closed.init _ hσ
      exact ⟨s, .init ((h.init_iff s).2 hσ), rfl⟩
    | step _ hστ ih =>
      obtain ⟨s, hs, rfl⟩ := ih
      obtain ⟨t, rfl⟩ := closed.step s _ hστ
      exact ⟨t, hs.step ((h.step_iff s t).2 hστ), rfl⟩
  · rintro ⟨s, hs, rfl⟩
    exact reachable_enc h hs

theorem invariant_iff (h : Agreement ρ initial step enc init next)
    (closed : Closed ρ initial step enc) (inv : State Γ → Prop) :
    (∀ σ, Reachable (initial.toStatePred.eval ρ) (step.toAction ρ) σ → inv σ) ↔
      ∀ s, Reachable init next s → inv (enc s) := by
  refine ⟨fun hinv s hs => hinv _ (reachable_enc h hs), fun hinv σ hσ => ?_⟩
  obtain ⟨s, hs, rfl⟩ := (reachable_iff h closed σ).1 hσ
  exact hinv s hs

theorem reachable_stutter {T : Type} (init : StatePred T) (next : Action T) (s : T) :
    Reachable init (fun s t => next s t ∨ s = t) s ↔ Reachable init next s := by
  constructor
  · intro hs
    induction hs with
    | init hs => exact .init hs
    | step _ hst ih =>
      rcases hst with hst | rfl
      · exact ih.step hst
      · exact ih
  · intro hs
    induction hs with
    | init hs => exact .init hs
    | step _ hst ih => exact ih.step (.inl hst)

theorem agreement_bracket {X : Type} [DecidableEq X] (h : Agreement ρ initial step enc init next)
    (injective : Function.Injective enc) (observe : Kernel.StateExpr Γ X)
    (full : ∀ ⦃σ τ⦄, observe ρ σ = observe ρ τ → σ = τ) :
    Agreement ρ initial (step.bracket observe) enc init (fun s t => next s t ∨ s = t) where
  init_iff := h.init_iff
  step_iff s t := by
    rw [Predicate.bracket_full _ _ _ _ _ full, h.step_iff]
    exact or_congr Iff.rfl ⟨congrArg enc, fun e => injective e⟩

theorem closed_bracket {X : Type} [DecidableEq X] (closed : Closed ρ initial step enc)
    (observe : Kernel.StateExpr Γ X) (full : ∀ ⦃σ τ⦄, observe ρ σ = observe ρ τ → σ = τ) :
    Closed ρ initial (step.bracket observe) enc where
  init := closed.init
  step s τ hτ := by
    rcases (Predicate.bracket_full _ _ _ _ _ full).1 hτ with hτ | rfl
    · exact closed.step s τ hτ
    · exact ⟨s, rfl⟩

/-! ## Behaviors of `Init /\ [][Next]_e` -/

section Behaviors

variable {X V : Type} {observe : Kernel.StateExpr Γ X} {view : S → V}

theorem sat_map_iff (h : Agreement ρ initial step enc init next)
    (hobs : ObservationAgreement ρ observe enc view) (τ : Behavior S) :
    (Formula.conj (.state (initial.toStatePred.eval ρ))
        (.alwaysBracket (step.toAction ρ) (observe ρ))).Sat (τ.map enc) ↔
      (Formula.conj (.state init) (.alwaysBracket next view)).Sat τ := by
  change (initial.toStatePred.eval ρ (enc (τ 0)) ∧ ∀ j, 0 ≤ j →
      step.toAction ρ (enc (τ j)) (enc (τ (j + 1))) ∨
        observe ρ (enc (τ (j + 1))) = observe ρ (enc (τ j))) ↔
    (init (τ 0) ∧ ∀ j, 0 ≤ j → next (τ j) (τ (j + 1)) ∨ view (τ (j + 1)) = view (τ j))
  simp only [← h.init_iff, ← h.step_iff, hobs.unchanged_iff]

theorem encoded_of_sat (closed : BracketClosed ρ initial step observe enc)
    {σ : Behavior (Kernel.State Γ)}
    (hσ : (Formula.conj (.state (initial.toStatePred.eval ρ))
        (.alwaysBracket (step.toAction ρ) (observe ρ))).Sat σ) (j : Nat) :
    ∃ s, enc s = σ j := by
  induction j with
  | zero => exact closed.init _ hσ.1
  | succ j ih =>
    obtain ⟨s, hs⟩ := ih
    have hstep : (step.toAction ρ).bracket (observe ρ) (σ j) (σ (j + 1)) := hσ.2 j (Nat.zero_le j)
    rw [← hs] at hstep
    exact closed.step s _ hstep

theorem sat_iff (h : Agreement ρ initial step enc init next)
    (hobs : ObservationAgreement ρ observe enc view)
    (closed : BracketClosed ρ initial step observe enc) (σ : Behavior (Kernel.State Γ)) :
    (Formula.conj (.state (initial.toStatePred.eval ρ))
        (.alwaysBracket (step.toAction ρ) (observe ρ))).Sat σ ↔
      ∃ τ : Behavior S, τ.map enc = σ ∧
        (Formula.conj (.state init) (.alwaysBracket next view)).Sat τ := by
  constructor
  · intro hσ
    let τ : Behavior S := fun j => Classical.choose (encoded_of_sat closed hσ j)
    have hτ : τ.map enc = σ := funext fun j => Classical.choose_spec (encoded_of_sat closed hσ j)
    refine ⟨τ, hτ, (sat_map_iff h hobs τ).1 ?_⟩
    rw [hτ]
    exact hσ
  · rintro ⟨τ, rfl, hτ⟩
    exact (sat_map_iff h hobs τ).2 hτ

theorem sat_iff_existsUnique (h : Agreement ρ initial step enc init next)
    (hobs : ObservationAgreement ρ observe enc view)
    (closed : BracketClosed ρ initial step observe enc) (injective : Function.Injective enc)
    (σ : Behavior (Kernel.State Γ)) :
    (Formula.conj (.state (initial.toStatePred.eval ρ))
        (.alwaysBracket (step.toAction ρ) (observe ρ))).Sat σ ↔
      ∃ τ : Behavior S, (τ.map enc = σ ∧
        (Formula.conj (.state init) (.alwaysBracket next view)).Sat τ) ∧
        ∀ τ' : Behavior S, τ'.map enc = σ → τ' = τ := by
  rw [sat_iff h hobs closed]
  exact ⟨fun ⟨τ, hτ⟩ => ⟨τ, hτ, fun τ' hτ' =>
    funext fun j => injective (congrFun (hτ'.trans hτ.1.symm) j)⟩, fun ⟨τ, hτ, _⟩ => ⟨τ, hτ⟩⟩

theorem refines_decode (h : Agreement ρ initial step enc init next)
    (hobs : ObservationAgreement ρ observe enc view)
    (closed : BracketClosed ρ initial step observe enc) {decode : Kernel.State Γ → S}
    (left : ∀ s, decode (enc s) = s) :
    General.Refines (Formula.conj (.state (initial.toStatePred.eval ρ))
        (.alwaysBracket (step.toAction ρ) (observe ρ))).Sat decode
      (Formula.conj (.state init) (.alwaysBracket next view)).Sat := fun σ hσ => by
  obtain ⟨τ, rfl, hτ⟩ := (sat_iff h hobs closed σ).1 hσ
  have : (τ.map enc).map decode = τ := funext fun j => left (τ j)
  rw [this]
  exact hτ

theorem observationAgreement_full (injective : Function.Injective enc)
    (full : ∀ ⦃σ τ⦄, observe ρ σ = observe ρ τ → σ = τ) :
    ObservationAgreement ρ observe enc (id : S → S) where
  unchanged_iff _ _ := ⟨fun e => injective (full e), fun e => congrArg (fun s => observe ρ (enc s)) e⟩

theorem bracketClosed_full (closed : Closed ρ initial step enc)
    (full : ∀ ⦃σ τ⦄, observe ρ σ = observe ρ τ → σ = τ) :
    BracketClosed ρ initial step observe enc where
  init := closed.init
  step s τ hτ := by
    rcases hτ with hτ | hτ
    · exact closed.step s τ hτ
    · exact ⟨s, (full hτ).symm⟩

end Behaviors

/-! ## Fairness of an auxiliary action -/

section Fairness

variable {X V : Type} {A : Kernel.StepPredicate Γ} {observe : Kernel.StateExpr Γ X}
  {a : Action S} {view : S → V}

theorem angleAgreement_of_closed
    (angle_iff : ∀ s t, (A.toAction ρ).angle (observe ρ) (enc s) (enc t) ↔ a.angle view s t)
    (closed : ∀ s τ, (A.toAction ρ).angle (observe ρ) (enc s) τ → ∃ t, enc t = τ) :
    AngleAgreement ρ A observe enc a view where
  angle_iff := angle_iff
  enabled_iff s := by
    constructor
    · rintro ⟨τ, hτ⟩
      obtain ⟨t, rfl⟩ := closed s τ hτ
      exact ⟨t, (angle_iff s t).1 hτ⟩
    · rintro ⟨t, ht⟩
      exact ⟨enc t, (angle_iff s t).2 ht⟩

theorem weakFair_map_iff (h : AngleAgreement ρ A observe enc a view) (τ : Behavior S) :
    (Formula.weakFair (A.toAction ρ) (observe ρ)).Sat (τ.map enc) ↔
      (Formula.weakFair a view).Sat τ := by
  simp only [Formula.Sat, Formula.holds_weakFair, Behavior.map, h.angle_iff, h.enabled_iff]

theorem strongFair_map_iff (h : AngleAgreement ρ A observe enc a view) (τ : Behavior S) :
    (Formula.strongFair (A.toAction ρ) (observe ρ)).Sat (τ.map enc) ↔
      (Formula.strongFair a view).Sat τ := by
  simp only [Formula.Sat, Formula.holds_strongFair, Behavior.map, h.angle_iff, h.enabled_iff]

end Fairness

end Silmaril.Proofs.Logic.Temporal.TLA.Encoding
