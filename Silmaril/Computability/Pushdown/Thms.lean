module

public import Silmaril.Computability.Pushdown.Defs
import Silmaril.Proofs.Computability.Pushdown.Run

public section

namespace Silmaril.Computability.Pushdown

universe u v w

variable {Q : Type u} {T : Type v} {Γ : Type w}

/-! ## The final conditions

`Config.FinalConfig` is the general final condition and the other three are instances of
it, so there is one acceptance convention and not four. Every one of them requires the
whole word read. -/

theorem Config.finalState_eq_finalConfig (F : Set Q) :
    Config.FinalState (T := T) (Γ := Γ) F = Config.FinalConfig F Set.univ := by
  funext c; simp [Config.FinalState, Config.FinalConfig]

theorem Config.emptyStack_eq_finalConfig :
    Config.EmptyStack (Q := Q) (T := T) (Γ := Γ)
      = Config.FinalConfig Set.univ {[]} := by
  funext c; simp [Config.EmptyStack, Config.FinalConfig]

theorem Config.finalStateEmptyStack_eq_finalConfig (F : Set Q) :
    Config.FinalStateEmptyStack (T := T) (Γ := Γ) F = Config.FinalConfig F {[]} := by
  funext c; simp [Config.FinalStateEmptyStack, Config.FinalConfig]

theorem Config.FinalConfig.read {F : Set Q} {S : Set (List Γ)} {c : Config Q T Γ}
    (h : Config.FinalConfig F S c) : c.input = [] := h.1

theorem Machine.languageByFinalState_eq (m : Machine Q T Γ) (F : Set Q) :
    m.languageByFinalState F = m.languageByFinalConfig F Set.univ := by
  rw [languageByFinalState, languageByFinalConfig, Config.finalState_eq_finalConfig]

theorem Machine.languageByEmptyStack_eq (m : Machine Q T Γ) :
    m.languageByEmptyStack = m.languageByFinalConfig Set.univ {[]} := by
  rw [languageByEmptyStack, languageByFinalConfig, Config.emptyStack_eq_finalConfig]

theorem Machine.languageByFinalStateEmptyStack_eq (m : Machine Q T Γ) (F : Set Q) :
    m.languageByFinalStateEmptyStack F = m.languageByFinalConfig F {[]} := by
  rw [languageByFinalStateEmptyStack, languageByFinalConfig,
    Config.finalStateEmptyStack_eq_finalConfig]

theorem Machine.mem_languageWith_iff {m : Machine Q T Γ} {accept : Config Q T Γ → Prop}
    {w : List T} :
    w ∈ m.languageWith accept ↔ ∃ c, m.Reaches (m.initial w) c ∧ accept c := Iff.rfl

theorem Machine.languageWith_congr {m : Machine Q T Γ} {p q : Config Q T Γ → Prop}
    (h : ∀ c, p c ↔ q c) : m.languageWith p = m.languageWith q := by
  ext w; exact exists_congr fun c => and_congr_right fun _ => h c

theorem Machine.mem_languageByEmptyStack_iff {m : Machine Q T Γ} {w : List T} :
    w ∈ m.languageByEmptyStack ↔
      ∃ c, m.Reaches (m.initial w) c ∧ c.input = [] ∧ c.stack = [] := Iff.rfl

/-! ## The step relation -/

theorem Machine.step_iff {m : Machine Q T Γ} {c c' : Config Q T Γ} :
    m.Step c c' ↔ ∃ t ∈ m.transitions, t.Applies c c' := Iff.rfl

theorem Machine.Step.reaches {m : Machine Q T Γ} {c c' : Config Q T Γ} (h : m.Step c c') :
    m.Reaches c c' := Relation.ReflTransGen.single h

theorem Machine.Reaches.refl {m : Machine Q T Γ} (c : Config Q T Γ) : m.Reaches c c :=
  Relation.ReflTransGen.refl

theorem Machine.Reaches.trans {m : Machine Q T Γ} {c c' c'' : Config Q T Γ}
    (h : m.Reaches c c') (h' : m.Reaches c' c'') : m.Reaches c c'' :=
  Relation.ReflTransGen.trans h h'

theorem Machine.Reaches.head {m : Machine Q T Γ} {c c' c'' : Config Q T Γ}
    (h : m.Step c c') (h' : m.Reaches c' c'') : m.Reaches c c'' :=
  Relation.ReflTransGen.head h h'

/-- An ε-move does not advance the head. -/
theorem Transition.Applies.input_eq_of_read_none {t : Transition Q T Γ}
    {c c' : Config Q T Γ} (h : t.Applies c c') (hread : t.read = none) :
    c.input = c'.input := by simpa [hread] using h.read

/-- Reading `a` advances the head over exactly one `a`. -/
theorem Transition.Applies.input_eq_of_read_some {t : Transition Q T Γ}
    {c c' : Config Q T Γ} {a : T} (h : t.Applies c c') (hread : t.read = some a) :
    c.input = a :: c'.input := by simpa [hread] using h.read

/-! ## Framing a run

A run reads a word and uses a stack prefix; it is unchanged by unread input after that
word and by stack below that prefix. Stated for reuse: the grammar bridge does not use
these. -/

theorem Transition.Applies.frame {t : Transition Q T Γ} {c c' : Config Q T Γ}
    (h : t.Applies c c') (w : List T) (β : List Γ) :
    t.Applies (c.frame w β) (c'.frame w β) :=
  Proofs.Computability.Pushdown.applies_frame h w β

theorem Machine.Step.frame {m : Machine Q T Γ} {c c' : Config Q T Γ} (h : m.Step c c')
    (w : List T) (β : List Γ) : m.Step (c.frame w β) (c'.frame w β) :=
  Proofs.Computability.Pushdown.step_frame h w β

theorem Machine.Reaches.frame {m : Machine Q T Γ} {c c' : Config Q T Γ}
    (h : m.Reaches c c') (w : List T) (β : List Γ) :
    m.Reaches (c.frame w β) (c'.frame w β) :=
  Proofs.Computability.Pushdown.reaches_frame h w β

/-! ## The control a machine can use is finite

`Q` and `Γ` may be arbitrary types, but a machine carries finitely many transitions, so
the states a run visits and the stack symbols it holds come from two lists computed from
the machine. -/

theorem Machine.state_mem_controlStates {m : Machine Q T Γ} {c c' : Config Q T Γ}
    (hc : c.state ∈ m.controlStates) (h : m.Reaches c c') : c'.state ∈ m.controlStates :=
  Proofs.Computability.Pushdown.state_mem_controlStates hc h

theorem Machine.state_mem_controlStates_of_initial {m : Machine Q T Γ} {w : List T}
    {c : Config Q T Γ} (h : m.Reaches (m.initial w) c) : c.state ∈ m.controlStates :=
  Proofs.Computability.Pushdown.state_mem_controlStates_of_initial h

theorem Machine.stack_subset_stackSymbols {m : Machine Q T Γ} {c c' : Config Q T Γ}
    (hc : ∀ x ∈ c.stack, x ∈ m.stackSymbols) (h : m.Reaches c c') :
    ∀ x ∈ c'.stack, x ∈ m.stackSymbols :=
  Proofs.Computability.Pushdown.stack_subset_stackSymbols hc h

theorem Machine.stack_subset_stackSymbols_of_initial {m : Machine Q T Γ} {w : List T}
    {c : Config Q T Γ} (h : m.Reaches (m.initial w) c) :
    ∀ x ∈ c.stack, x ∈ m.stackSymbols :=
  Proofs.Computability.Pushdown.stack_subset_stackSymbols_of_initial h

/-! ## Finite witnesses

A run is a finite list of transitions. These theorems say the executable replay is exactly
the step relation, that reachability is exactly the existence of a witness list of the
machine's own transitions, and that the Boolean acceptance check on a witness
characterizes the accepted words. -/

section Executable

variable [DecidableEq Q] [DecidableEq T] [DecidableEq Γ]

theorem Transition.apply?_eq_some_iff {t : Transition Q T Γ} {c c' : Config Q T Γ} :
    t.apply? c = some c' ↔ t.Applies c c' :=
  Proofs.Computability.Pushdown.apply?_eq_some_iff

@[simp] theorem replay_nil (c : Config Q T Γ) : replay [] c = some c := rfl

theorem replay_cons (t : Transition Q T Γ) (ts : List (Transition Q T Γ))
    (c : Config Q T Γ) : replay (t :: ts) c = (t.apply? c).bind (replay ts) := rfl

theorem replay_append (ts₁ ts₂ : List (Transition Q T Γ)) (c : Config Q T Γ) :
    replay (ts₁ ++ ts₂) c = (replay ts₁ c).bind (replay ts₂) :=
  Proofs.Computability.Pushdown.replay_append ts₁ ts₂ c

theorem Machine.reaches_iff_exists_witness {m : Machine Q T Γ} {c c' : Config Q T Γ} :
    m.Reaches c c' ↔ ∃ ts, m.IsWitness ts ∧ replay ts c = some c' :=
  Proofs.Computability.Pushdown.reaches_iff_exists_witness

theorem Machine.isWitness_eq_true_iff {m : Machine Q T Γ} {ts : List (Transition Q T Γ)} :
    m.isWitness ts = true ↔ m.IsWitness ts :=
  Proofs.Computability.Pushdown.isWitness_eq_true_iff

theorem Machine.acceptsWith_eq_true_iff {m : Machine Q T Γ}
    {accept : Config Q T Γ → Bool} {w : List T} {ts : List (Transition Q T Γ)} :
    m.acceptsWith accept w ts = true ↔
      m.IsWitness ts ∧ ∃ c, replay ts (m.initial w) = some c ∧ accept c = true :=
  Proofs.Computability.Pushdown.acceptsWith_eq_true_iff

/-- Acceptance is the existence of a finite witness the Boolean check accepts. A concrete
acceptance is therefore exhibited and checked by computation. -/
theorem Machine.mem_languageWith_iff_exists_witness {m : Machine Q T Γ}
    {accept : Config Q T Γ → Bool} {w : List T} :
    w ∈ m.languageWith (fun c => accept c = true) ↔
      ∃ ts, m.acceptsWith accept w ts = true :=
  Proofs.Computability.Pushdown.mem_languageWith_iff_exists_witness

omit [DecidableEq Q] [DecidableEq T] [DecidableEq Γ] in
theorem Machine.emptyStackCheck_eq_true_iff {c : Config Q T Γ} :
    Machine.emptyStackCheck c = true ↔ c.EmptyStack :=
  Proofs.Computability.Pushdown.emptyStackCheck_eq_true_iff

omit [DecidableEq Q] [DecidableEq T] [DecidableEq Γ] in
/-- The empty-stack language is exactly the one the Boolean empty-stack check cuts out, so
the witness characterization above applies to it. -/
theorem Machine.languageByEmptyStack_eq_check (m : Machine Q T Γ) :
    m.languageByEmptyStack = m.languageWith fun c => Machine.emptyStackCheck c = true :=
  Machine.languageWith_congr fun _ => Machine.emptyStackCheck_eq_true_iff.symm

/-- Acceptance by empty stack is exactly the existence of a finite witness the Boolean
check accepts. -/
theorem Machine.mem_languageByEmptyStack_iff_exists_witness {m : Machine Q T Γ}
    {w : List T} :
    w ∈ m.languageByEmptyStack ↔
      ∃ ts, m.acceptsWith Machine.emptyStackCheck w ts = true := by
  rw [m.languageByEmptyStack_eq_check]
  exact Machine.mem_languageWith_iff_exists_witness

/-- A witness accepted by `acceptsWith` at the empty-stack check puts the word in the
language accepted by empty stack. -/
theorem Machine.mem_languageByEmptyStack_of_acceptsWith {m : Machine Q T Γ} {w : List T}
    {ts : List (Transition Q T Γ)}
    (h : m.acceptsWith Machine.emptyStackCheck w ts = true) :
    w ∈ m.languageByEmptyStack :=
  Machine.mem_languageByEmptyStack_iff_exists_witness.2 ⟨ts, h⟩

end Executable

end Silmaril.Computability.Pushdown
