module

public import Silmaril.Computability.Pushdown.Alternating.Defs
public import Silmaril.Computability.Pushdown.Thms

public section

namespace Silmaril.Proofs.Computability.Pushdown.Alternating

open Silmaril.Computability.Pushdown
open Silmaril.Computability.Pushdown.Alternating (Universal)

universe u v w

variable {Q : Type u} {T : Type v} {Γ : Type w}

/-! ## A list-level fact about `Forall₂` -/

theorem forall₂_exists_of_mem {α β : Type*} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) {x : α} (hx : x ∈ l₁) : ∃ y ∈ l₂, R x y := by
  induction h with
  | nil => simp at hx
  | cons hr _ ih =>
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨_, by simp, hr⟩
    · obtain ⟨y, hy, hR⟩ := ih hx
      exact ⟨y, List.mem_cons_of_mem _ hy, hR⟩

/-! ## The input conventions -/

/-- A successor's unread input is a suffix of the configuration's: the head only advances,
and universal branching does not hand a branch input the others did not have. -/
theorem applies_input_suffix {t : Transition Q T Γ} {c c' : Config Q T Γ}
    (h : t.Applies c c') : c'.input <:+ c.input :=
  ⟨t.read.toList, h.read.symm⟩

/-- Every member of a usable universal group leaves the configuration's own state, so a
group whose `source` disagrees with its members is unusable. The field matters only for a
group with no members. -/
theorem source_eq_of_forall₂ {g : Universal Q T Γ} {c : Config Q T Γ}
    {succ : List (Config Q T Γ)}
    (h : List.Forall₂ (fun t c' => t.Applies c c') g.members succ) :
    ∀ t ∈ g.members, t.source = c.state := by
  intro t ht
  obtain ⟨_, _, happly⟩ := forall₂_exists_of_mem h ht
  exact happly.source.symm

/-! ## Inversion, the vacuous universal branch and dead ends -/

theorem accepts_iff {m : Alternating.Machine Q T Γ} {accept : Config Q T Γ → Prop}
    {c : Config Q T Γ} :
    m.Accepts accept c ↔
      accept c ∨
      (∃ t ∈ m.existential, ∃ c', t.Applies c c' ∧ m.Accepts accept c') ∨
      (∃ g ∈ m.universal, g.source = c.state ∧ ∃ succ,
        List.Forall₂ (fun t c' => t.Applies c c') g.members succ ∧
          ∀ c' ∈ succ, m.Accepts accept c') := by
  constructor
  · intro h
    cases h with
    | final hacc => exact Or.inl hacc
    | existential t ht happly hrest => exact Or.inr (Or.inl ⟨t, ht, _, happly, hrest⟩)
    | universal g hg hsource succ happly hrest =>
      exact Or.inr (Or.inr ⟨g, hg, hsource, succ, happly, hrest⟩)
  · rintro (hacc | ⟨t, ht, c', happly, hrest⟩ | ⟨g, hg, hsource, succ, happly, hrest⟩)
    · exact .final hacc
    · exact .existential t ht happly hrest
    · exact .universal g hg hsource succ happly hrest

/-- The vacuous universal branch: a group with no members accepts at its source outright,
whatever the input and the stack. This is the only vacuous acceptance in the model. -/
theorem accepts_of_mem_universal_nil {m : Alternating.Machine Q T Γ} {accept : Config Q T Γ → Prop}
    {q : Q} {c : Config Q T Γ} (hg : (⟨q, []⟩ : Universal Q T Γ) ∈ m.universal)
    (hsource : q = c.state) : m.Accepts accept c :=
  .universal ⟨q, []⟩ hg hsource [] List.Forall₂.nil (by simp)

/-- A universal group one of whose members has no successor is unusable: it is not
vacuously satisfied. -/
theorem not_usable_of_member_stuck {g : Universal Q T Γ} {c : Config Q T Γ}
    {t : Transition Q T Γ} (ht : t ∈ g.members) (hstuck : ∀ c', ¬ t.Applies c c')
    (succ : List (Config Q T Γ)) :
    ¬ List.Forall₂ (fun t c' => t.Applies c c') g.members succ := by
  intro h
  obtain ⟨c', _, happly⟩ := forall₂_exists_of_mem h ht
  exact hstuck c' happly

/-- A dead end does not accept: a configuration that is not final, at which no existential
transition applies, and at which every universal group of the right source has a member
with no successor. In particular a universal dead end does **not** accept vacuously —
only an explicit empty group does. -/
theorem not_accepts_of_deadEnd {m : Alternating.Machine Q T Γ} {accept : Config Q T Γ → Prop}
    {c : Config Q T Γ} (hfinal : ¬ accept c)
    (hex : ∀ t ∈ m.existential, ∀ c', ¬ t.Applies c c')
    (huniv : ∀ g ∈ m.universal, g.source = c.state →
      ∃ t ∈ g.members, ∀ c', ¬ t.Applies c c') :
    ¬ m.Accepts accept c := by
  intro h
  rcases accepts_iff.1 h with hacc | ⟨t, ht, c', happly, _⟩ | ⟨g, hg, hsource, succ, happly, _⟩
  · exact hfinal hacc
  · exact hex t ht c' happly
  · obtain ⟨t, htm, hstuck⟩ := huniv g hg hsource
    exact not_usable_of_member_stuck htm hstuck succ happly

/-! ## Monotonicity in the final condition -/

theorem accepts_mono {m : Alternating.Machine Q T Γ} {p q : Config Q T Γ → Prop}
    (hpq : ∀ c, p c → q c) {c : Config Q T Γ} (h : m.Accepts p c) : m.Accepts q c := by
  induction h with
  | final hacc => exact .final (hpq _ hacc)
  | existential t ht happly _ ih => exact .existential t ht happly ih
  | universal g hg hsource succ happly _ ih => exact .universal g hg hsource succ happly ih

/-! ## The finite control -/

theorem mem_transitions_of_mem_existential {m : Alternating.Machine Q T Γ} {t : Transition Q T Γ}
    (h : t ∈ m.existential) : t ∈ m.transitions :=
  List.mem_append_left _ h

theorem mem_transitions_of_mem_members {m : Alternating.Machine Q T Γ} {g : Universal Q T Γ}
    {t : Transition Q T Γ} (hg : g ∈ m.universal) (ht : t ∈ g.members) :
    t ∈ m.transitions :=
  List.mem_append_right _ (List.mem_flatMap.2 ⟨g, hg, ht⟩)

theorem mem_transitions_of_step {m : Alternating.Machine Q T Γ} {c c' : Config Q T Γ}
    (h : m.Step c c') : ∃ t ∈ m.transitions, t.Applies c c' := by
  rcases h with ⟨t, ht, happly⟩ | ⟨g, hg, _, t, ht, happly⟩
  · exact ⟨t, mem_transitions_of_mem_existential ht, happly⟩
  · exact ⟨t, mem_transitions_of_mem_members hg ht, happly⟩

theorem state_mem_controlStates {m : Alternating.Machine Q T Γ} {c c' : Config Q T Γ}
    (hc : c.state ∈ m.controlStates) (h : m.Reaches c c') :
    c'.state ∈ m.controlStates := by
  induction h with
  | refl => exact hc
  | tail _ hlast _ =>
    obtain ⟨t, ht, happly⟩ := mem_transitions_of_step hlast
    exact List.mem_append_right _ (List.mem_flatMap.2 ⟨t, ht, by simp [happly.target]⟩)

theorem state_mem_controlStates_of_initial {m : Alternating.Machine Q T Γ} {w : List T}
    {c : Config Q T Γ} (h : m.Reaches (m.initial w) c) : c.state ∈ m.controlStates :=
  state_mem_controlStates (by simp [Alternating.Machine.controlStates, Alternating.Machine.initial]) h

theorem stack_subset_stackSymbols {m : Alternating.Machine Q T Γ} {c c' : Config Q T Γ}
    (hc : ∀ x ∈ c.stack, x ∈ m.stackSymbols) (h : m.Reaches c c') :
    ∀ x ∈ c'.stack, x ∈ m.stackSymbols := by
  induction h with
  | refl => exact hc
  | tail _ hlast ih =>
    obtain ⟨t, ht, happly⟩ := mem_transitions_of_step hlast
    obtain ⟨rest, hstack, hstack'⟩ := happly.stack
    intro x hx
    rw [hstack'] at hx
    rcases List.mem_append.1 hx with hpush | hrest
    · exact List.mem_append_right _ (List.mem_flatMap.2 ⟨t, ht, by simp [hpush]⟩)
    · exact ih x (by simp [hstack, hrest])

theorem stack_subset_stackSymbols_of_initial {m : Alternating.Machine Q T Γ} {w : List T}
    {c : Config Q T Γ} (h : m.Reaches (m.initial w) c) :
    ∀ x ∈ c.stack, x ∈ m.stackSymbols :=
  stack_subset_stackSymbols (fun _ hx => List.mem_append_left _ hx) h

/-! ## Ordinary machines as alternating ones

With no universal groups, acceptance is exactly the existential acceptance of the base
module: some run reaches a configuration meeting the final condition. So reading an
ordinary machine as an alternating one is conservative. -/

theorem accepts_ofNondeterministic_iff {m : Machine Q T Γ}
    {accept : Config Q T Γ → Prop} {c : Config Q T Γ} :
    (Alternating.Machine.ofNondeterministic m).Accepts accept c ↔
      ∃ c', m.Reaches c c' ∧ accept c' := by
  constructor
  · intro h
    induction h with
    | final hacc => exact ⟨_, Relation.ReflTransGen.refl, hacc⟩
    | existential t ht happly _ ih =>
      obtain ⟨c'', hreach, hacc⟩ := ih
      exact ⟨c'', Relation.ReflTransGen.head ⟨t, ht, happly⟩ hreach, hacc⟩
    | universal g hg _ _ _ _ _ => simp [Alternating.Machine.ofNondeterministic] at hg
  · rintro ⟨c', hreach, hacc⟩
    induction hreach using Relation.ReflTransGen.head_induction_on with
    | refl => exact .final hacc
    | head hstep _ ih =>
      obtain ⟨t, ht, happly⟩ := hstep
      exact .existential t ht happly ih

theorem acceptsWith_ofNondeterministic_iff {m : Machine Q T Γ}
    {accept : Config Q T Γ → Prop} {w : List T} :
    (Alternating.Machine.ofNondeterministic m).AcceptsWith accept w ↔ m.AcceptsWith accept w :=
  accepts_ofNondeterministic_iff

theorem languageWith_ofNondeterministic (m : Machine Q T Γ)
    (accept : Config Q T Γ → Prop) :
    (Alternating.Machine.ofNondeterministic m).languageWith accept = m.languageWith accept := by
  ext w; exact acceptsWith_ofNondeterministic_iff

/-! ## Acceptance proof trees as data

A configuration is accepted exactly when some finite tree checks at it. The forward
direction turns an acceptance proof into checkable data; the backward direction is what
lets a concrete acceptance, universal branches included, be discharged by computation. -/

section Trees

variable [DecidableEq Q] [DecidableEq T] [DecidableEq Γ]

open Silmaril.Computability.Pushdown.Alternating (Tree)

mutual

theorem accepts_of_check {m : Alternating.Machine Q T Γ} {accept : Config Q T Γ → Bool} :
    ∀ (τ : Tree Q T Γ) (c : Config Q T Γ), Tree.check m accept τ c = true →
      m.Accepts (fun c => accept c = true) c
  | .leaf, _, h => .final h
  | .existential t child, c, h => by
      rw [Tree.check, Bool.and_eq_true] at h
      obtain ⟨ht, h⟩ := h
      cases happ : t.apply? c with
      | none => rw [happ] at h; simp at h
      | some c' =>
        rw [happ] at h
        exact .existential t (by simpa using ht) (Transition.apply?_eq_some_iff.1 happ)
          (accepts_of_check child c' h)
  | .universal g children, c, h => by
      rw [Tree.check, Bool.and_eq_true, Bool.and_eq_true] at h
      obtain ⟨⟨hg, hsource⟩, h⟩ := h
      obtain ⟨succ, happly, hrest⟩ := accepts_of_checkAll g.members children c h
      exact .universal g (by simpa using hg) (by simpa using hsource) succ happly hrest

theorem accepts_of_checkAll {m : Alternating.Machine Q T Γ}
    {accept : Config Q T Γ → Bool} :
    ∀ (ts : List (Transition Q T Γ)) (τs : List (Tree Q T Γ)) (c : Config Q T Γ),
      Tree.checkAll m accept ts τs c = true →
        ∃ succ, List.Forall₂ (fun t c' => t.Applies c c') ts succ ∧
          ∀ c' ∈ succ, m.Accepts (fun c => accept c = true) c'
  | [], [], _, _ => ⟨[], .nil, by simp⟩
  | [], _ :: _, _, h => by rw [Tree.checkAll] at h; simp at h
  | _ :: _, [], _, h => by rw [Tree.checkAll] at h; simp at h
  | t :: ts, τ :: τs, c, h => by
      rw [Tree.checkAll, Bool.and_eq_true] at h
      obtain ⟨hhead, htail⟩ := h
      cases happ : t.apply? c with
      | none => rw [happ] at hhead; simp at hhead
      | some c' =>
        rw [happ] at hhead
        obtain ⟨succ, happly, hrest⟩ := accepts_of_checkAll ts τs c htail
        refine ⟨c' :: succ, .cons (Transition.apply?_eq_some_iff.1 happ) happly, ?_⟩
        intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact accepts_of_check τ _ hhead
        · exact hrest x hx

end

/-- Dead end, by computation: no existential transition applies and every group of the
right source has a member that does not, both as `apply?` equations, which are decidable
for decidable alphabets. -/
theorem not_accepts_of_apply?_eq_none {m : Alternating.Machine Q T Γ}
    {accept : Config Q T Γ → Prop} {c : Config Q T Γ} (hfinal : ¬ accept c)
    (hex : ∀ t ∈ m.existential, t.apply? c = none)
    (huniv : ∀ g ∈ m.universal, g.source = c.state →
      ∃ t ∈ g.members, t.apply? c = none) :
    ¬ m.Accepts accept c := by
  refine not_accepts_of_deadEnd hfinal (fun t ht c' happly => ?_) fun g hg hsource => ?_
  · exact absurd ((hex t ht).symm.trans (Transition.apply?_eq_some_iff.2 happly)) (by simp)
  · obtain ⟨t, ht, hnone⟩ := huniv g hg hsource
    exact ⟨t, ht, fun c' happly =>
      absurd (hnone.symm.trans (Transition.apply?_eq_some_iff.2 happly)) (by simp)⟩

theorem exists_children_of_forall₂ {m : Alternating.Machine Q T Γ}
    {accept : Config Q T Γ → Bool} {c : Config Q T Γ} (ts : List (Transition Q T Γ)) :
    ∀ succ : List (Config Q T Γ),
      List.Forall₂ (fun t c' => t.Applies c c') ts succ →
      (∀ c' ∈ succ, ∃ τ, Tree.check m accept τ c' = true) →
      ∃ children, Tree.checkAll m accept ts children c = true := by
  induction ts with
  | nil =>
    intro succ happly _
    cases happly
    exact ⟨[], rfl⟩
  | cons t ts ih =>
    intro succ happly hrest
    cases succ with
    | nil => cases happly
    | cons c' succ =>
      obtain ⟨happ, htail⟩ := List.forall₂_cons.1 happly
      obtain ⟨τ, hτ⟩ := hrest c' (by simp)
      obtain ⟨children, hchildren⟩ := ih succ htail fun x hx => hrest x (by simp [hx])
      refine ⟨τ :: children, ?_⟩
      rw [Tree.checkAll, Transition.apply?_eq_some_iff.2 happ]
      simp [hτ, hchildren]

theorem exists_tree_of_accepts {m : Alternating.Machine Q T Γ}
    {accept : Config Q T Γ → Bool} {c : Config Q T Γ}
    (h : m.Accepts (fun c => accept c = true) c) :
    ∃ τ, Tree.check m accept τ c = true := by
  induction h with
  | final hacc => exact ⟨.leaf, hacc⟩
  | @existential c c' t ht happly _ ih =>
    obtain ⟨τ, hτ⟩ := ih
    refine ⟨.existential t τ, ?_⟩
    rw [Tree.check, Transition.apply?_eq_some_iff.2 happly]
    simp [hτ, ht]
  | @universal c g hg hsource succ happly _ ih =>
    obtain ⟨children, hchildren⟩ := exists_children_of_forall₂ g.members succ happly ih
    refine ⟨.universal g children, ?_⟩
    rw [Tree.check]
    simp [hg, hsource, hchildren]

/-- A configuration is accepted exactly when some finite acceptance proof tree checks at
it. -/
theorem accepts_iff_exists_tree {m : Alternating.Machine Q T Γ}
    {accept : Config Q T Γ → Bool} {c : Config Q T Γ} :
    m.Accepts (fun c => accept c = true) c ↔ ∃ τ, Tree.check m accept τ c = true :=
  ⟨exists_tree_of_accepts, fun ⟨τ, hτ⟩ => accepts_of_check τ c hτ⟩

theorem acceptsWith_iff_exists_tree {m : Alternating.Machine Q T Γ}
    {accept : Config Q T Γ → Bool} {w : List T} :
    m.AcceptsWith (fun c => accept c = true) w ↔
      ∃ τ, m.acceptsWith accept w τ = true :=
  accepts_iff_exists_tree

end Trees

end Silmaril.Proofs.Computability.Pushdown.Alternating
