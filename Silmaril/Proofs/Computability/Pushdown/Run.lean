module

public import Silmaril.Computability.Pushdown.Defs

public section

namespace Silmaril.Proofs.Computability.Pushdown

open Silmaril.Computability.Pushdown

universe u v w

variable {Q : Type u} {T : Type v} {Γ : Type w}

/-! ## Framing a run

A run is unaffected by input left unread after the word it reads and by stack left below
the stack it uses: both the step relation and its reflexive transitive closure are stable
under `Config.frame`. This lets a run on a stack segment be reused inside a larger stack.
It is stated for reuse by later constructions; the grammar bridge in
`Silmaril.Proofs.Computability.Pushdown.Grammar` does not use it, building its runs
directly by induction on the stack. -/

theorem applies_frame {t : Transition Q T Γ} {c c' : Config Q T Γ} (h : t.Applies c c')
    (w : List T) (β : List Γ) : t.Applies (c.frame w β) (c'.frame w β) := by
  obtain ⟨rest, hstack, hstack'⟩ := h.stack
  exact
    { source := h.source
      target := h.target
      read := by simp [Config.frame, h.read]
      stack := ⟨rest ++ β, by simp [Config.frame, hstack], by simp [Config.frame, hstack']⟩ }

theorem step_frame {m : Machine Q T Γ} {c c' : Config Q T Γ} (h : m.Step c c')
    (w : List T) (β : List Γ) : m.Step (c.frame w β) (c'.frame w β) := by
  obtain ⟨t, ht, happly⟩ := h
  exact ⟨t, ht, applies_frame happly w β⟩

theorem reaches_frame {m : Machine Q T Γ} {c c' : Config Q T Γ} (h : m.Reaches c c')
    (w : List T) (β : List Γ) : m.Reaches (c.frame w β) (c'.frame w β) := by
  induction h with
  | refl => exact .refl
  | tail _ hlast ih => exact ih.tail (step_frame hlast w β)

/-! ## The finite control

The start state and the endpoints of the transitions bound the control states a run can
reach; the initial stack and the stack words of the transitions bound the stack symbols it
can hold. Both bounds are lists computed from the machine, so the control a machine uses
is finite even when its state and stack types are not. -/

theorem state_mem_controlStates {m : Machine Q T Γ} {c c' : Config Q T Γ}
    (hc : c.state ∈ m.controlStates) (h : m.Reaches c c') :
    c'.state ∈ m.controlStates := by
  induction h with
  | refl => exact hc
  | tail _ hlast _ =>
    obtain ⟨t, ht, happly⟩ := hlast
    exact List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨t, ht, by simp [happly.target]⟩)

theorem state_mem_controlStates_of_initial {m : Machine Q T Γ} {w : List T}
    {c : Config Q T Γ} (h : m.Reaches (m.initial w) c) : c.state ∈ m.controlStates :=
  state_mem_controlStates (by simp [Machine.controlStates, Machine.initial]) h

theorem stack_subset_stackSymbols {m : Machine Q T Γ} {c c' : Config Q T Γ}
    (hc : ∀ x ∈ c.stack, x ∈ m.stackSymbols) (h : m.Reaches c c') :
    ∀ x ∈ c'.stack, x ∈ m.stackSymbols := by
  induction h with
  | refl => exact hc
  | tail _ hlast ih =>
    obtain ⟨t, ht, happly⟩ := hlast
    obtain ⟨rest, hstack, hstack'⟩ := happly.stack
    intro x hx
    rw [hstack'] at hx
    rcases List.mem_append.1 hx with hpush | hrest
    · exact List.mem_append_right _ (List.mem_flatMap.2 ⟨t, ht, by simp [hpush]⟩)
    · exact ih x (by simp [hstack, hrest])

theorem stack_subset_stackSymbols_of_initial {m : Machine Q T Γ} {w : List T}
    {c : Config Q T Γ} (h : m.Reaches (m.initial w) c) :
    ∀ x ∈ c.stack, x ∈ m.stackSymbols :=
  stack_subset_stackSymbols (fun _ hx => List.mem_append_left _ hx) h

/-! ## Finite witnesses

`Transition.apply?` is the executable one-step action and agrees with `Applies` exactly;
`replay` runs a list of transitions; and a run of the machine is the same thing as a list
of its own transitions that replays. -/

section Executable

variable [DecidableEq Q] [DecidableEq T] [DecidableEq Γ]

theorem apply?_eq_some_iff {t : Transition Q T Γ} {c c' : Config Q T Γ} :
    t.apply? c = some c' ↔ t.Applies c c' := by
  rw [Transition.apply?]
  split
  · rename_i hcond
    obtain ⟨hstate, hread, hpop⟩ := hcond
    have hread' : t.read.toList ++ c.input.drop t.read.toList.length = c.input :=
      List.prefix_iff_eq_append.1 hread
    have hpop' : t.pop ++ c.stack.drop t.pop.length = c.stack :=
      List.prefix_iff_eq_append.1 hpop
    constructor
    · intro h
      obtain rfl := Option.some.inj h
      exact
        { source := hstate
          target := rfl
          read := hread'.symm
          stack := ⟨c.stack.drop t.pop.length, hpop'.symm, rfl⟩ }
    · intro h
      obtain ⟨rest, hstack, hstack'⟩ := h.stack
      have hinput : c.input.drop t.read.toList.length = c'.input := by
        rw [h.read]; exact List.drop_left' rfl
      have hrest : c.stack.drop t.pop.length = rest := by
        rw [hstack]; exact List.drop_left' rfl
      refine congrArg some ?_
      obtain ⟨state, input, stack⟩ := c'
      refine Config.mk.injEq .. ▸ ⟨h.target.symm, hinput, ?_⟩
      rw [hrest]; exact hstack'.symm
  · rename_i hcond
    simp only [reduceCtorEq, false_iff]
    intro h
    obtain ⟨rest, hstack, -⟩ := h.stack
    exact hcond ⟨h.source, ⟨c'.input, h.read.symm⟩, ⟨rest, hstack.symm⟩⟩

theorem replay_nil (c : Config Q T Γ) : replay [] c = some c := rfl

theorem replay_cons (t : Transition Q T Γ) (ts : List (Transition Q T Γ))
    (c : Config Q T Γ) : replay (t :: ts) c = (t.apply? c).bind (replay ts) := rfl

theorem replay_append (ts₁ ts₂ : List (Transition Q T Γ)) (c : Config Q T Γ) :
    replay (ts₁ ++ ts₂) c = (replay ts₁ c).bind (replay ts₂) := by
  induction ts₁ generalizing c with
  | nil => simp [replay]
  | cons t ts ih =>
    cases h : t.apply? c with
    | none => simp [replay, h]
    | some c₁ => simp [replay, h, ih]

/-- A run of the machine is a list of its own transitions that replays. The forward
direction turns a reachability proof into a finite witness; the backward direction checks
a candidate witness. -/
theorem reaches_iff_exists_witness {m : Machine Q T Γ} {c c' : Config Q T Γ} :
    m.Reaches c c' ↔ ∃ ts, m.IsWitness ts ∧ replay ts c = some c' := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨[], by simp [Machine.IsWitness], rfl⟩
    | tail _ hlast ih =>
      obtain ⟨ts, hts, hreplay⟩ := ih
      obtain ⟨t, ht, happly⟩ := hlast
      refine ⟨ts ++ [t], ?_, ?_⟩
      · intro s hs
        rcases List.mem_append.1 hs with hs | hs
        · exact hts s hs
        · obtain rfl := List.mem_singleton.1 hs
          exact ht
      · rw [replay_append, hreplay]
        simp [replay, apply?_eq_some_iff.2 happly]
  · rintro ⟨ts, hts, hreplay⟩
    induction ts generalizing c with
    | nil =>
      obtain rfl := Option.some.inj hreplay
      exact .refl
    | cons t ts ih =>
      rw [replay_cons] at hreplay
      cases h : t.apply? c with
      | none => rw [h] at hreplay; simp at hreplay
      | some c₁ =>
        rw [h, Option.bind_some] at hreplay
        refine Relation.ReflTransGen.head ⟨t, hts t (by simp), apply?_eq_some_iff.1 h⟩ ?_
        exact ih (fun s hs => hts s (by simp [hs])) hreplay

theorem isWitness_eq_true_iff {m : Machine Q T Γ} {ts : List (Transition Q T Γ)} :
    m.isWitness ts = true ↔ m.IsWitness ts := by
  simp [Machine.isWitness, Machine.IsWitness]

theorem acceptsWith_eq_true_iff {m : Machine Q T Γ} {accept : Config Q T Γ → Bool}
    {w : List T} {ts : List (Transition Q T Γ)} :
    m.acceptsWith accept w ts = true ↔
      m.IsWitness ts ∧ ∃ c, replay ts (m.initial w) = some c ∧ accept c = true := by
  rw [Machine.acceptsWith, Bool.and_eq_true, isWitness_eq_true_iff]
  refine and_congr_right fun _ => ?_
  cases h : replay ts (m.initial w) with
  | none => simp
  | some c => simp

/-- Membership in an accepted language is exactly the existence of a finite witness the
Boolean check accepts. -/
theorem mem_languageWith_iff_exists_witness {m : Machine Q T Γ}
    {accept : Config Q T Γ → Bool} {w : List T} :
    w ∈ m.languageWith (fun c => accept c = true) ↔
      ∃ ts, m.acceptsWith accept w ts = true := by
  constructor
  · rintro ⟨c, hreaches, haccept⟩
    obtain ⟨ts, hts, hreplay⟩ := reaches_iff_exists_witness.1 hreaches
    exact ⟨ts, acceptsWith_eq_true_iff.2 ⟨hts, c, hreplay, haccept⟩⟩
  · rintro ⟨ts, hts⟩
    obtain ⟨hwitness, c, hreplay, haccept⟩ := acceptsWith_eq_true_iff.1 hts
    exact ⟨c, reaches_iff_exists_witness.2 ⟨ts, hwitness, hreplay⟩, haccept⟩

omit [DecidableEq Q] [DecidableEq T] [DecidableEq Γ] in
theorem emptyStackCheck_eq_true_iff {c : Config Q T Γ} :
    Machine.emptyStackCheck c = true ↔ c.EmptyStack := by
  simp [Machine.emptyStackCheck, Config.EmptyStack, Config.Read]

end Executable

end Silmaril.Proofs.Computability.Pushdown
