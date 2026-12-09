module

public import Silmaril.Computability.Pushdown.Alternating.Defs
public import Silmaril.Computability.Pushdown.Thms
import Silmaril.Proofs.Computability.Pushdown.Alternating

public section

namespace Silmaril.Computability.Pushdown.Alternating

universe u v w

variable {Q : Type u} {T : Type v} {Γ : Type w}

/-! ## The input conventions

The head only advances, and universal branching duplicates the configuration rather than
dividing the word: a successor's unread input is a suffix of the configuration's. Since
every final condition requires `Config.Read`, every branch of an accepting tree must
consume its whole remainder. -/

theorem applies_input_suffix {t : Transition Q T Γ} {c c' : Config Q T Γ}
    (h : t.Applies c c') : c'.input <:+ c.input :=
  Proofs.Computability.Pushdown.Alternating.applies_input_suffix h

/-- Every member of a usable universal group leaves the configuration's own state, so a
group whose `source` disagrees with its members is unusable; the field matters only for a
group with no members. -/
theorem source_eq_of_forall₂ {g : Universal Q T Γ} {c : Config Q T Γ}
    {succ : List (Config Q T Γ)}
    (h : List.Forall₂ (fun t c' => t.Applies c c') g.members succ) :
    ∀ t ∈ g.members, t.source = c.state :=
  Proofs.Computability.Pushdown.Alternating.source_eq_of_forall₂ h

/-! ## Inversion, the vacuous universal branch and dead ends -/

/-- Acceptance holds in exactly the three ways the constructors give and no other. -/
theorem Machine.accepts_iff {m : Machine Q T Γ} {accept : Config Q T Γ → Prop}
    {c : Config Q T Γ} :
    m.Accepts accept c ↔
      accept c ∨
      (∃ t ∈ m.existential, ∃ c', t.Applies c c' ∧ m.Accepts accept c') ∨
      (∃ g ∈ m.universal, g.source = c.state ∧ ∃ succ,
        List.Forall₂ (fun t c' => t.Applies c c') g.members succ ∧
          ∀ c' ∈ succ, m.Accepts accept c') :=
  Proofs.Computability.Pushdown.Alternating.accepts_iff

/-- **The empty universal choice.** A group with no members accepts at its source
outright, whatever the input and the stack: both of its obligations are empty. This is the
only vacuous acceptance in the model — a universal *dead end* does not accept, because the
model carries no implicit group. -/
theorem Machine.accepts_of_mem_universal_nil {m : Machine Q T Γ}
    {accept : Config Q T Γ → Prop} {q : Q} {c : Config Q T Γ}
    (hg : (⟨q, []⟩ : Universal Q T Γ) ∈ m.universal) (hsource : q = c.state) :
    m.Accepts accept c :=
  Proofs.Computability.Pushdown.Alternating.accepts_of_mem_universal_nil hg hsource

/-- A universal group one of whose members has no successor is unusable, not vacuously
satisfied. -/
theorem not_usable_of_member_stuck {g : Universal Q T Γ} {c : Config Q T Γ}
    {t : Transition Q T Γ} (ht : t ∈ g.members) (hstuck : ∀ c', ¬ t.Applies c c')
    (succ : List (Config Q T Γ)) :
    ¬ List.Forall₂ (fun t c' => t.Applies c c') g.members succ :=
  Proofs.Computability.Pushdown.Alternating.not_usable_of_member_stuck ht hstuck succ

/-- **Dead ends reject.** A configuration that is not final, at which no existential
transition applies, and at which every group of the right source has a stuck member, does
not accept. -/
theorem Machine.not_accepts_of_deadEnd {m : Machine Q T Γ}
    {accept : Config Q T Γ → Prop} {c : Config Q T Γ} (hfinal : ¬ accept c)
    (hex : ∀ t ∈ m.existential, ∀ c', ¬ t.Applies c c')
    (huniv : ∀ g ∈ m.universal, g.source = c.state →
      ∃ t ∈ g.members, ∀ c', ¬ t.Applies c c') :
    ¬ m.Accepts accept c :=
  Proofs.Computability.Pushdown.Alternating.not_accepts_of_deadEnd hfinal hex huniv

/-- A machine with no moves at all accepts only the configurations that are already
final. -/
theorem Machine.not_accepts_of_no_moves {m : Machine Q T Γ}
    {accept : Config Q T Γ → Prop} {c : Config Q T Γ} (hfinal : ¬ accept c)
    (hex : m.existential = []) (huniv : m.universal = []) : ¬ m.Accepts accept c :=
  Machine.not_accepts_of_deadEnd hfinal (by simp [hex]) (by simp [huniv])

theorem Machine.Accepts.mono {m : Machine Q T Γ} {p q : Config Q T Γ → Prop}
    (hpq : ∀ c, p c → q c) {c : Config Q T Γ} (h : m.Accepts p c) : m.Accepts q c :=
  Proofs.Computability.Pushdown.Alternating.accepts_mono hpq h

/-! ## The control an accepting tree can use is finite

`Machine.Step` forgets which quantifier produced a successor, so it over-approximates the
configurations any proof tree visits; these bounds are lists computed from the machine. -/

theorem Machine.mem_transitions_of_mem_existential {m : Machine Q T Γ}
    {t : Transition Q T Γ} (h : t ∈ m.existential) : t ∈ m.transitions :=
  Proofs.Computability.Pushdown.Alternating.mem_transitions_of_mem_existential h

theorem Machine.mem_transitions_of_mem_members {m : Machine Q T Γ}
    {g : Universal Q T Γ} {t : Transition Q T Γ} (hg : g ∈ m.universal)
    (ht : t ∈ g.members) : t ∈ m.transitions :=
  Proofs.Computability.Pushdown.Alternating.mem_transitions_of_mem_members hg ht

theorem Machine.mem_transitions_of_step {m : Machine Q T Γ} {c c' : Config Q T Γ}
    (h : m.Step c c') : ∃ t ∈ m.transitions, t.Applies c c' :=
  Proofs.Computability.Pushdown.Alternating.mem_transitions_of_step h

theorem Machine.state_mem_controlStates {m : Machine Q T Γ} {c c' : Config Q T Γ}
    (hc : c.state ∈ m.controlStates) (h : m.Reaches c c') : c'.state ∈ m.controlStates :=
  Proofs.Computability.Pushdown.Alternating.state_mem_controlStates hc h

theorem Machine.state_mem_controlStates_of_initial {m : Machine Q T Γ} {w : List T}
    {c : Config Q T Γ} (h : m.Reaches (m.initial w) c) : c.state ∈ m.controlStates :=
  Proofs.Computability.Pushdown.Alternating.state_mem_controlStates_of_initial h

theorem Machine.stack_subset_stackSymbols {m : Machine Q T Γ} {c c' : Config Q T Γ}
    (hc : ∀ x ∈ c.stack, x ∈ m.stackSymbols) (h : m.Reaches c c') :
    ∀ x ∈ c'.stack, x ∈ m.stackSymbols :=
  Proofs.Computability.Pushdown.Alternating.stack_subset_stackSymbols hc h

theorem Machine.stack_subset_stackSymbols_of_initial {m : Machine Q T Γ} {w : List T}
    {c : Config Q T Γ} (h : m.Reaches (m.initial w) c) :
    ∀ x ∈ c.stack, x ∈ m.stackSymbols :=
  Proofs.Computability.Pushdown.Alternating.stack_subset_stackSymbols_of_initial h

/-! ## Ordinary machines as alternating ones

**The conservative embedding.** With all transitions existential and no universal groups,
alternating acceptance is exactly the existential acceptance of
`Silmaril.Computability.Pushdown`: some run reaches a configuration meeting the final
condition. So nothing about the base model's acceptance changes under the embedding, in
either direction. -/

theorem Machine.accepts_ofNondeterministic_iff {m : Pushdown.Machine Q T Γ}
    {accept : Config Q T Γ → Prop} {c : Config Q T Γ} :
    (Machine.ofNondeterministic m).Accepts accept c ↔
      ∃ c', m.Reaches c c' ∧ accept c' :=
  Proofs.Computability.Pushdown.Alternating.accepts_ofNondeterministic_iff

theorem Machine.acceptsWith_ofNondeterministic_iff {m : Pushdown.Machine Q T Γ}
    {accept : Config Q T Γ → Prop} {w : List T} :
    (Machine.ofNondeterministic m).AcceptsWith accept w ↔ m.AcceptsWith accept w :=
  Proofs.Computability.Pushdown.Alternating.acceptsWith_ofNondeterministic_iff

/-- The embedding preserves every accepted language, for every final condition. -/
theorem Machine.languageWith_ofNondeterministic (m : Pushdown.Machine Q T Γ)
    (accept : Config Q T Γ → Prop) :
    (Machine.ofNondeterministic m).languageWith accept = m.languageWith accept :=
  Proofs.Computability.Pushdown.Alternating.languageWith_ofNondeterministic m accept

theorem Machine.languageByEmptyStack_ofNondeterministic (m : Pushdown.Machine Q T Γ) :
    (Machine.ofNondeterministic m).languageByEmptyStack = m.languageByEmptyStack :=
  Machine.languageWith_ofNondeterministic m Config.EmptyStack

theorem Machine.languageByFinalState_ofNondeterministic (m : Pushdown.Machine Q T Γ)
    (F : Set Q) :
    (Machine.ofNondeterministic m).languageByFinalState F = m.languageByFinalState F :=
  Machine.languageWith_ofNondeterministic m (Config.FinalState F)

theorem Machine.languageByFinalConfig_ofNondeterministic (m : Pushdown.Machine Q T Γ)
    (F : Set Q) (S : Set (List Γ)) :
    (Machine.ofNondeterministic m).languageByFinalConfig F S
      = m.languageByFinalConfig F S :=
  Machine.languageWith_ofNondeterministic m (Config.FinalConfig F S)

/-! ## Acceptance proof trees as data

A configuration is accepted exactly when some finite tree checks at it, so a concrete
acceptance — universal branches included — can be exhibited and checked by computation.
The checker puts no bound on the tree, so a *failed* check of one tree says nothing about
the configuration: these theorems give no decision procedure and no rejection. -/

section Trees

variable [DecidableEq Q] [DecidableEq T] [DecidableEq Γ]

/-- **Dead ends reject, by computation.** The same as
`Machine.not_accepts_of_deadEnd` with the "does not apply" obligations as `apply?`
equations, which `decide` can discharge for a concrete machine. -/
theorem Machine.not_accepts_of_apply?_eq_none {m : Machine Q T Γ}
    {accept : Config Q T Γ → Prop} {c : Config Q T Γ} (hfinal : ¬ accept c)
    (hex : ∀ t ∈ m.existential, t.apply? c = none)
    (huniv : ∀ g ∈ m.universal, g.source = c.state →
      ∃ t ∈ g.members, t.apply? c = none) :
    ¬ m.Accepts accept c :=
  Proofs.Computability.Pushdown.Alternating.not_accepts_of_apply?_eq_none hfinal hex huniv

theorem accepts_of_check {m : Machine Q T Γ} {accept : Config Q T Γ → Bool}
    (τ : Tree Q T Γ) (c : Config Q T Γ) (h : Tree.check m accept τ c = true) :
    m.Accepts (fun c => accept c = true) c :=
  Proofs.Computability.Pushdown.Alternating.accepts_of_check τ c h

theorem exists_tree_of_accepts {m : Machine Q T Γ} {accept : Config Q T Γ → Bool}
    {c : Config Q T Γ} (h : m.Accepts (fun c => accept c = true) c) :
    ∃ τ, Tree.check m accept τ c = true :=
  Proofs.Computability.Pushdown.Alternating.exists_tree_of_accepts h

/-- A configuration is accepted exactly when some finite acceptance proof tree checks at
it. -/
theorem accepts_iff_exists_tree {m : Machine Q T Γ} {accept : Config Q T Γ → Bool}
    {c : Config Q T Γ} :
    m.Accepts (fun c => accept c = true) c ↔ ∃ τ, Tree.check m accept τ c = true :=
  Proofs.Computability.Pushdown.Alternating.accepts_iff_exists_tree

theorem Machine.acceptsWith_iff_exists_tree {m : Machine Q T Γ}
    {accept : Config Q T Γ → Bool} {w : List T} :
    m.AcceptsWith (fun c => accept c = true) w ↔
      ∃ τ, m.acceptsWith accept w τ = true :=
  Proofs.Computability.Pushdown.Alternating.acceptsWith_iff_exists_tree

/-- A checked tree puts the word in the language accepted by empty stack. -/
theorem Machine.mem_languageByEmptyStack_of_acceptsWith {m : Machine Q T Γ} {w : List T}
    {τ : Tree Q T Γ} (h : m.acceptsWith Pushdown.Machine.emptyStackCheck w τ = true) :
    w ∈ m.languageByEmptyStack := by
  refine Machine.Accepts.mono (fun c hc => ?_) (accepts_of_check τ _ h)
  exact Pushdown.Machine.emptyStackCheck_eq_true_iff.1 hc

end Trees

end Silmaril.Computability.Pushdown.Alternating
