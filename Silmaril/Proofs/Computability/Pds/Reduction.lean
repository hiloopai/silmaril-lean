module

public import Silmaril.Computability.Pds.Defs

public section

namespace Silmaril.Proofs.Computability.Pds

open Silmaril.Computability.Pushdown
open Silmaril.Computability.Pds

universe u v

variable {Q : Type u} {T : Type v} {Γ : Type v}

/-! ## Two list facts -/

theorem forall₂_exists_of_mem {α β : Type*} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) {x : α} (hx : x ∈ l₁) : ∃ y ∈ l₂, R x y := by
  induction h with
  | nil => simp at hx
  | cons hr _ ih =>
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨_, by simp, hr⟩
    · obtain ⟨y, hy, hR⟩ := ih hx
      exact ⟨y, List.mem_cons_of_mem _ hy, hR⟩

theorem sum_map_le {α : Type*} {l : List α} {f : α → Nat} {c : Nat}
    (h : ∀ x ∈ l, f x ≤ c) : (l.map f).sum ≤ l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have hrest := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    have ha := h a (by simp)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

/-- A nonempty `drop` exposes the letter at that position. -/
theorem of_drop_eq_cons {w : List T} {i : Nat} {a : T} {rest : List T}
    (h : w.drop i = a :: rest) :
    i < w.length ∧ w[i]? = some a ∧ rest = w.drop (i + 1) := by
  have hlt : i < w.length := by
    by_contra hle
    rw [List.drop_eq_nil_of_le (by omega)] at h
    exact absurd h (by simp)
  have hcons : w.drop i = w[i] :: w.drop (i + 1) := List.drop_eq_getElem_cons hlt
  rw [hcons] at h
  obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.1 h
  exact ⟨hlt, by simp [List.getElem?_eq_getElem hlt], rfl⟩

/-! ## The popped symbol -/

theorem popSymbol?_eq_some_iff {t : Transition Q T Γ} {γ : Γ} :
    popSymbol? t = some γ ↔ t.pop = [γ] := by
  unfold popSymbol?
  match hp : t.pop with
  | [] => simp
  | [a] => simp
  | a :: b :: l => simp

/-! ## Reading at a position -/

section Reduction

variable [DecidableEq Q] [DecidableEq T] [DecidableEq Γ]

omit [DecidableEq Q] [DecidableEq Γ] in
theorem readsAt_of_read_none {w : List T} {i : Nat} {t : Transition Q T Γ}
    (h : t.read = none) : readsAt w i t = true := by simp [readsAt, h]

omit [DecidableEq Q] [DecidableEq T] [DecidableEq Γ] in
theorem positionAfter_of_read_none {i : Nat} {t : Transition Q T Γ} (h : t.read = none) :
    positionAfter i t = i := by simp [positionAfter, h]

omit [DecidableEq Q] [DecidableEq T] [DecidableEq Γ] in
theorem positionAfter_of_read_some {i : Nat} {t : Transition Q T Γ} {a : T}
    (h : t.read = some a) : positionAfter i t = i + 1 := by simp [positionAfter, h]

omit [DecidableEq Q] [DecidableEq Γ] in
theorem getElem?_of_readsAt_read_some {w : List T} {i : Nat} {t : Transition Q T Γ}
    {a : T} (hread : t.read = some a) (h : readsAt w i t = true) : w[i]? = some a := by
  simpa [readsAt, hread] using h

omit [DecidableEq Q] [DecidableEq Γ] in
/-- What `readsAt` means for the word: the head advances over exactly what the transition
reads, and over nothing for an ε-move. -/
theorem drop_eq_read_append {w : List T} {i : Nat} {t : Transition Q T Γ}
    (h : readsAt w i t = true) :
    w.drop i = t.read.toList ++ w.drop (positionAfter i t) := by
  cases hread : t.read with
  | none => simp [positionAfter_of_read_none hread]
  | some a =>
    obtain ⟨hlt, hw⟩ :=
      List.getElem?_eq_some_iff.1 (getElem?_of_readsAt_read_some hread h)
    have hcons : w.drop i = a :: w.drop (i + 1) := by
      rw [← hw]; exact List.drop_eq_getElem_cons hlt
    simp [positionAfter_of_read_some hread, hcons]

omit [DecidableEq Q] [DecidableEq Γ] in
theorem positionAfter_le {w : List T} {i : Nat} {t : Transition Q T Γ}
    (hi : i ≤ w.length) (h : readsAt w i t = true) : positionAfter i t ≤ w.length := by
  cases hread : t.read with
  | none => simpa [positionAfter_of_read_none hread] using hi
  | some a =>
    obtain ⟨hlt, -⟩ :=
      List.getElem?_eq_some_iff.1 (getElem?_of_readsAt_read_some hread h)
    rw [positionAfter_of_read_some hread]
    omega

omit [DecidableEq Q] [DecidableEq Γ] in
/-- The step facts the reduction needs about one applying transition: it can read where the
head is, its successor's unread input is the word from the next position, and that position
is still in range. -/
theorem applies_step {w : List T} {i : Nat} (hi : i ≤ w.length) {t : Transition Q T Γ}
    {c c' : Config Q T Γ} (happly : t.Applies c c') (hinput : c.input = w.drop i) :
    readsAt w i t = true ∧ c'.input = w.drop (positionAfter i t) ∧
      positionAfter i t ≤ w.length := by
  cases hread : t.read with
  | none =>
    have hreads := readsAt_of_read_none (w := w) (i := i) hread
    refine ⟨hreads, ?_, positionAfter_le hi hreads⟩
    rw [positionAfter_of_read_none hread, ← hinput]
    simpa [hread] using happly.read.symm
  | some a =>
    have hcons : w.drop i = a :: c'.input := by
      rw [← hinput]; simpa [hread] using happly.read
    obtain ⟨hlt, hget, hrest⟩ := of_drop_eq_cons hcons
    have hreads : readsAt w i t = true := by simp [readsAt, hread, hget]
    refine ⟨hreads, ?_, positionAfter_le hi hreads⟩
    rw [positionAfter_of_read_some hread]
    exact hrest

/-! ## Inverting the construction -/

omit [DecidableEq Q] [DecidableEq Γ] in
theorem existRule?_eq_some {w : List T} {i : Nat} {t : Transition Q T Γ} {γ : Γ}
    (hpop : t.pop = [γ]) (hreads : readsAt w i t = true) :
    existRule? w i t = some ⟨(t.source, i), γ, [targetAt i t]⟩ := by
  rw [existRule?, popSymbol?_eq_some_iff.2 hpop, Option.bind_some]
  simp [hreads]

omit [DecidableEq Q] [DecidableEq Γ] in
theorem of_existRule?_eq_some {w : List T} {i : Nat} {t : Transition Q T Γ}
    {r : Rule (Q × Nat) Γ} (h : existRule? w i t = some r) :
    ∃ γ, t.pop = [γ] ∧ readsAt w i t = true ∧
      r = ⟨(t.source, i), γ, [targetAt i t]⟩ := by
  rw [existRule?] at h
  obtain ⟨γ, hγ, h⟩ := Option.bind_eq_some_iff.1 h
  by_cases hreads : readsAt w i t = true
  · simp only [hreads, ite_true, Option.some.injEq] at h
    exact ⟨γ, popSymbol?_eq_some_iff.1 hγ, hreads, h.symm⟩
  · simp only [Bool.not_eq_true] at hreads
    simp [hreads] at h

theorem groupUsable_iff {w : List T} {i : Nat} {g : Alternating.Universal Q T Γ} {γ : Γ} :
    groupUsable w i g γ = true ↔
      ∀ t ∈ g.members, t.source = g.source ∧ t.pop = [γ] ∧ readsAt w i t = true := by
  simp [groupUsable, List.all_eq_true, and_assoc]

theorem groupRule?_eq_some {w : List T} {i : Nat} {g : Alternating.Universal Q T Γ} {γ : Γ}
    {t₀ : Transition Q T Γ} {ts : List (Transition Q T Γ)} (hmem : g.members = t₀ :: ts)
    (hall : ∀ t ∈ g.members, t.source = g.source ∧ t.pop = [γ] ∧ readsAt w i t = true) :
    groupRule? w i g = some ⟨(g.source, i), γ, g.members.map (targetAt i)⟩ := by
  have hhead : g.members.head?.bind popSymbol? = some γ := by
    rw [hmem]
    simpa using popSymbol?_eq_some_iff.2 (hall t₀ (by rw [hmem]; simp)).2.1
  rw [groupRule?, hhead, Option.bind_some]
  simp [groupUsable_iff.2 hall]

theorem of_groupRule?_eq_some {w : List T} {i : Nat} {g : Alternating.Universal Q T Γ}
    {r : Rule (Q × Nat) Γ} (h : groupRule? w i g = some r) :
    ∃ γ, g.members ≠ [] ∧
      (∀ t ∈ g.members, t.source = g.source ∧ t.pop = [γ] ∧ readsAt w i t = true) ∧
      r = ⟨(g.source, i), γ, g.members.map (targetAt i)⟩ := by
  rw [groupRule?] at h
  obtain ⟨γ, hγ, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨t₀, hhead, -⟩ := Option.bind_eq_some_iff.1 hγ
  have hne : g.members ≠ [] := by
    cases hm : g.members with
    | nil => rw [hm] at hhead; simp at hhead
    | cons a l => simp
  by_cases hcheck : groupUsable w i g γ = true
  · simp only [hcheck, ite_true, Option.some.injEq] at h
    exact ⟨γ, hne, groupUsable_iff.1 hcheck, h.symm⟩
  · simp only [Bool.not_eq_true] at hcheck
    simp [hcheck] at h

theorem mem_rules_iff {m : Alternating.Machine Q T Γ} {w : List T} {r : Rule (Q × Nat) Γ} :
    r ∈ (ofMachine m w).rules ↔
      ∃ i, i ≤ w.length ∧
        ((∃ t ∈ m.existential, existRule? w i t = some r) ∨
          ∃ g ∈ m.universal, groupRule? w i g = some r) := by
  simp only [ofMachine, List.mem_flatMap, List.mem_range, List.mem_append,
    List.mem_filterMap]
  constructor
  · rintro ⟨i, hi, h⟩
    exact ⟨i, by omega, h⟩
  · rintro ⟨i, hi, h⟩
    exact ⟨i, by omega, h⟩

/-! ## The positions and the size of the system -/

/-- Every position the rules mention is at most `w.length`, so the control uses at most
`w.length + 1` positions. -/
theorem position_le_of_mem_rules {m : Alternating.Machine Q T Γ} {w : List T}
    {r : Rule (Q × Nat) Γ} (hr : r ∈ (ofMachine m w).rules) :
    r.source.2 ≤ w.length ∧ ∀ tg ∈ r.targets, tg.location.2 ≤ w.length := by
  obtain ⟨i, hi, hcase⟩ := mem_rules_iff.1 hr
  rcases hcase with ⟨t, -, ht⟩ | ⟨g, -, hg⟩
  · obtain ⟨γ, -, hreads, rfl⟩ := of_existRule?_eq_some ht
    refine ⟨hi, fun tg htg => ?_⟩
    obtain rfl : tg = targetAt i t := by simpa using htg
    exact positionAfter_le hi hreads
  · obtain ⟨γ, -, hall, rfl⟩ := of_groupRule?_eq_some hg
    refine ⟨hi, fun tg htg => ?_⟩
    obtain ⟨t, htm, rfl⟩ := List.mem_map.1 htg
    exact positionAfter_le hi (hall t htm).2.2

/-- A size bound on the compiled system: at most one rule per transition or group and per
position. -/
theorem length_rules_le (m : Alternating.Machine Q T Γ) (w : List T) :
    (ofMachine m w).rules.length ≤
      (w.length + 1) * (m.existential.length + m.universal.length) := by
  rw [ofMachine, List.length_flatMap]
  refine le_trans (sum_map_le (c := m.existential.length + m.universal.length)
    fun i _ => ?_) (by simp)
  rw [List.length_append]
  exact Nat.add_le_add (List.length_filterMap_le _ _) (List.length_filterMap_le _ _)

/-! ## Machine acceptance to reachability -/

theorem reaches_of_accepts {m : Alternating.Machine Q T Γ} {w : List T}
    {accept : Config Q T Γ → Prop} (hpop : PopsOne m) {c : Config Q T Γ}
    (h : m.Accepts accept c) :
    ∀ i, i ≤ w.length → c.input = w.drop i →
      (ofMachine m w).Reaches (target m w accept) (configAt c.state i c.stack) := by
  induction h with
  | @final c hacc =>
    intro i _ hinput
    refine System.Reaches.leaf (Or.inl ?_)
    show accept ⟨c.state, w.drop i, c.stack⟩
    rw [← hinput]
    exact hacc
  | @existential c c' t ht happly _ ih =>
    intro i hi hinput
    obtain ⟨γ, hγ⟩ := hpop t (Alternating.Machine.mem_transitions_of_mem_existential ht)
    obtain ⟨rest, hstack, hstack'⟩ := happly.stack
    obtain ⟨hreads, hinput', hle⟩ := applies_step hi happly hinput
    refine System.Reaches.rule ⟨(t.source, i), γ, [targetAt i t]⟩
      (mem_rules_iff.2 ⟨i, hi, Or.inl ⟨t, ht, existRule?_eq_some hγ hreads⟩⟩)
      (by simp [configAt, happly.source]) rest
      (by simpa [configAt, hγ] using hstack) ?_
    intro tg htg
    obtain rfl : tg = targetAt i t := by simpa using htg
    have hrec := ih (positionAfter i t) hle hinput'
    rw [show (configAt c'.state (positionAfter i t) c'.stack : Config (Q × Nat) Γ)
      = ⟨(c'.state, positionAfter i t), c'.stack⟩ from rfl, happly.target, hstack'] at hrec
    simpa [targetAt] using hrec
  | @universal c g hg hsource succ happly _ ih =>
    intro i hi hinput
    match hmem : g.members with
    | [] =>
      refine System.Reaches.leaf (Or.inr ?_)
      obtain ⟨gs, gm⟩ := g
      simp only at hmem hsource
      subst hmem
      subst hsource
      exact hg
    | t₀ :: ts =>
      obtain ⟨c₀, -, happly₀⟩ :=
        forall₂_exists_of_mem happly (x := t₀) (by rw [hmem]; simp)
      obtain ⟨γ, hγ⟩ :=
        hpop t₀ (Alternating.Machine.mem_transitions_of_mem_members hg (by rw [hmem]; simp))
      obtain ⟨rest, hstack₀, -⟩ := happly₀.stack
      rw [hγ, List.singleton_append] at hstack₀
      have hall : ∀ t ∈ g.members,
          t.source = g.source ∧ t.pop = [γ] ∧ readsAt w i t = true := by
        intro t htm
        obtain ⟨ct, -, happlyt⟩ := forall₂_exists_of_mem happly htm
        obtain ⟨γt, hγt⟩ :=
          hpop t (Alternating.Machine.mem_transitions_of_mem_members hg htm)
        obtain ⟨restt, hstackt, -⟩ := happlyt.stack
        rw [hγt, List.singleton_append] at hstackt
        obtain ⟨rfl, -⟩ := List.cons_eq_cons.1 (hstackt.symm.trans hstack₀)
        exact ⟨(hsource.trans happlyt.source).symm, hγt,
          (applies_step hi happlyt hinput).1⟩
      refine System.Reaches.rule ⟨(g.source, i), γ, g.members.map (targetAt i)⟩
        (mem_rules_iff.2 ⟨i, hi, Or.inr ⟨g, hg, groupRule?_eq_some hmem hall⟩⟩)
        (by simp [configAt, hsource]) rest
        (by simpa [configAt] using hstack₀) ?_
      intro tg htg
      obtain ⟨t, htm, rfl⟩ := List.mem_map.1 htg
      obtain ⟨ct, hct, happlyt⟩ := forall₂_exists_of_mem happly htm
      obtain ⟨-, hinputt, hlet⟩ := applies_step hi happlyt hinput
      obtain ⟨restt, hstackt, hstackt'⟩ := happlyt.stack
      rw [(hall t htm).2.1, List.singleton_append] at hstackt
      obtain ⟨-, rfl⟩ := List.cons_eq_cons.1 (hstackt.symm.trans hstack₀)
      have hrec := ih ct hct (positionAfter i t) hlet hinputt
      rw [show (configAt ct.state (positionAfter i t) ct.stack : Config (Q × Nat) Γ)
        = ⟨(ct.state, positionAfter i t), ct.stack⟩ from rfl, happlyt.target,
        hstackt'] at hrec
      exact hrec

/-! ## Reachability back to machine acceptance -/

omit [DecidableEq Q] [DecidableEq Γ] in
/-- One target of a compiled rule, read back as a transition applying at the machine
configuration the location and stack denote. -/
theorem applies_of_target {w : List T} {i : Nat} {t : Transition Q T Γ} {γ : Γ}
    {rest : List Γ} {q : Q} (hsource : t.source = q) (hpop : t.pop = [γ])
    (hreads : readsAt w i t = true) :
    t.Applies ⟨q, w.drop i, γ :: rest⟩
      ⟨t.target, w.drop (positionAfter i t), t.push ++ rest⟩ :=
  { source := hsource.symm
    target := rfl
    read := drop_eq_read_append hreads
    stack := ⟨rest, by simp [hpop], rfl⟩ }

theorem accepts_of_reaches {m : Alternating.Machine Q T Γ} {w : List T}
    {accept : Config Q T Γ → Prop} {c : Config (Q × Nat) Γ}
    (h : (ofMachine m w).Reaches (target m w accept) c) :
    m.Accepts accept (machineConfig w c) := by
  induction h with
  | @leaf c hc =>
    rcases hc with hacc | hg
    · exact .final hacc
    · exact Alternating.Machine.accepts_of_mem_universal_nil hg rfl
  | @rule c r hr hsource rest hstack _ ih =>
    obtain ⟨i, -, hcase⟩ := mem_rules_iff.1 hr
    rcases hcase with ⟨t, ht, hrule⟩ | ⟨g, hg, hrule⟩
    · obtain ⟨γ, hγ, hreads, rfl⟩ := of_existRule?_eq_some hrule
      have hmc : machineConfig w c = ⟨t.source, w.drop i, c.stack⟩ := by
        simp only [machineConfig, ← hsource]
      refine Alternating.Machine.Accepts.existential t ht
        (c' := ⟨t.target, w.drop (positionAfter i t), t.push ++ rest⟩) ?_ ?_
      · rw [hmc, hstack]
        exact applies_of_target rfl hγ hreads
      · have hrec := ih (targetAt i t) (by simp)
        simpa [machineConfig, targetAt] using hrec
    · obtain ⟨γ, -, hall, rfl⟩ := of_groupRule?_eq_some hrule
      have hmc : machineConfig w c = ⟨g.source, w.drop i, c.stack⟩ := by
        simp only [machineConfig, ← hsource]
      refine Alternating.Machine.Accepts.universal g hg (by rw [hmc])
        (g.members.map fun t =>
          ⟨t.target, w.drop (positionAfter i t), t.push ++ rest⟩) ?_ ?_
      · refine List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun t htm => ?_)
        obtain ⟨hsrc, hp, hrd⟩ := hall t htm
        rw [hmc, hstack]
        exact applies_of_target hsrc hp hrd
      · intro c' hc'
        obtain ⟨t, htm, rfl⟩ := List.mem_map.1 hc'
        have hrec := ih (targetAt i t) (List.mem_map.2 ⟨t, htm, rfl⟩)
        simpa [machineConfig, targetAt] using hrec

/-! ## The correspondence -/

theorem reaches_iff_accepts {m : Alternating.Machine Q T Γ} {w : List T}
    {accept : Config Q T Γ → Prop} (hpop : PopsOne m) {q : Q} {i : Nat}
    {stack : List Γ} (hi : i ≤ w.length) :
    (ofMachine m w).Reaches (target m w accept) (configAt q i stack) ↔
      m.Accepts accept ⟨q, w.drop i, stack⟩ := by
  constructor
  · intro h
    exact accepts_of_reaches h
  · intro h
    exact reaches_of_accepts hpop h i hi rfl

theorem reaches_iff_acceptsWith {m : Alternating.Machine Q T Γ} {w : List T}
    {accept : Config Q T Γ → Prop} (hpop : PopsOne m) :
    (ofMachine m w).Reaches (target m w accept)
        (configAt m.start 0 m.initialStack) ↔
      m.AcceptsWith accept w := by
  rw [reaches_iff_accepts hpop (Nat.zero_le _)]
  simp [Alternating.Machine.AcceptsWith, Alternating.Machine.initial]

end Reduction

end Silmaril.Proofs.Computability.Pds
