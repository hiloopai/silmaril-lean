module

public import Silmaril.Computability.Pds.Defs
import Silmaril.Proofs.Computability.Pds.Reachability
import Silmaril.Proofs.Computability.Pds.Reduction

public section

namespace Silmaril.Computability.Pds

open Silmaril.Computability.Pushdown

universe u v

variable {P : Type u} {Γ : Type v}

/-! ## Inverting reachability -/

/-- Reachability holds in exactly the two ways the constructors give and no other. -/
theorem System.reaches_iff {s : System P Γ} {tgt : Config P Γ → Prop} {c : Config P Γ} :
    s.Reaches tgt c ↔
      tgt c ∨ ∃ r ∈ s.rules, r.source = c.location ∧ ∃ rest,
        c.stack = r.pop :: rest ∧
          ∀ t ∈ r.targets, s.Reaches tgt ⟨t.location, t.push ++ rest⟩ :=
  Proofs.Computability.Pds.reaches_iff

theorem System.Reaches.mono {s : System P Γ} {p q : Config P Γ → Prop}
    (hpq : ∀ c, p c → q c) {c : Config P Γ} (h : s.Reaches p c) : s.Reaches q c :=
  Proofs.Computability.Pds.reaches_mono hpq h

/-! ## The vacuous branch, dead ends and the empty stack -/

/-- A rule with no targets reaches outright: its obligation is empty. This is the rule
`⟨p, γ⟩ ↪ ∅`, and it is the only vacuous reachability in the model. -/
theorem System.reaches_of_targets_nil {s : System P Γ} {tgt : Config P Γ → Prop}
    {c : Config P Γ} {r : Rule P Γ} (hr : r ∈ s.rules) (hsource : r.source = c.location)
    (rest : List Γ) (hstack : c.stack = r.pop :: rest) (hnil : r.targets = []) :
    s.Reaches tgt c :=
  Proofs.Computability.Pds.reaches_of_targets_nil hr hsource rest hstack hnil

/-- **Dead ends reach nothing**: a configuration outside the target set at which no rule is
enabled. -/
theorem System.not_reaches_of_deadEnd {s : System P Γ} {tgt : Config P Γ → Prop}
    {c : Config P Γ} (hc : ¬ tgt c)
    (hrule : ∀ r ∈ s.rules, r.source = c.location → ∀ rest, c.stack ≠ r.pop :: rest) :
    ¬ s.Reaches tgt c :=
  Proofs.Computability.Pds.not_reaches_of_deadEnd hc hrule

/-- A rule one of whose targets reaches nothing is useless, not vacuously satisfied. -/
theorem not_usable_of_target_stuck {s : System P Γ} {tgt : Config P Γ → Prop}
    {r : Rule P Γ} {t : Target P Γ} (ht : t ∈ r.targets) {rest : List Γ}
    (hstuck : ¬ s.Reaches tgt ⟨t.location, t.push ++ rest⟩) :
    ¬ ∀ t' ∈ r.targets, s.Reaches tgt ⟨t'.location, t'.push ++ rest⟩ :=
  Proofs.Computability.Pds.not_usable_of_target_stuck ht hstuck

/-- **Nothing can be done on an empty stack**: every rule pops a symbol, so an
empty-stacked configuration reaches the target set exactly when it is already in it. This
is why the reduction carries the automaton's empty universal groups in the *target set*
rather than in a rule. -/
theorem System.reaches_iff_target_of_stack_nil {s : System P Γ}
    {tgt : Config P Γ → Prop} {c : Config P Γ} (h : c.stack = []) :
    s.Reaches tgt c ↔ tgt c :=
  Proofs.Computability.Pds.reaches_iff_target_of_stack_nil h

/-! ## The locations and stack symbols a system mentions -/

theorem System.location_mem_locations {s : System P Γ} {r : Rule P Γ} (hr : r ∈ s.rules) :
    r.source ∈ s.locations ∧ ∀ t ∈ r.targets, t.location ∈ s.locations :=
  Proofs.Computability.Pds.location_mem_locations hr

theorem System.pop_mem_stackSymbols {s : System P Γ} {r : Rule P Γ} (hr : r ∈ s.rules) :
    r.pop ∈ s.stackSymbols :=
  Proofs.Computability.Pds.pop_mem_stackSymbols hr

/-! ## The reduction -/

section Reduction

variable {Q : Type u} {T : Type v} [DecidableEq Q] [DecidableEq T] [DecidableEq Γ]

omit [DecidableEq Q] [DecidableEq T] [DecidableEq Γ] in
theorem popSymbol?_eq_some_iff {t : Transition Q T Γ} {γ : Γ} :
    popSymbol? t = some γ ↔ t.pop = [γ] :=
  Proofs.Computability.Pds.popSymbol?_eq_some_iff

omit [DecidableEq Q] [DecidableEq Γ] in
/-- What `readsAt` means for the word: the head advances over exactly what the transition
reads, and over nothing for an ε-move. -/
theorem drop_eq_read_append {w : List T} {i : Nat} {t : Transition Q T Γ}
    (h : readsAt w i t = true) :
    w.drop i = t.read.toList ++ w.drop (positionAfter i t) :=
  Proofs.Computability.Pds.drop_eq_read_append h

omit [DecidableEq Q] [DecidableEq Γ] in
theorem positionAfter_le {w : List T} {i : Nat} {t : Transition Q T Γ}
    (hi : i ≤ w.length) (h : readsAt w i t = true) : positionAfter i t ≤ w.length :=
  Proofs.Computability.Pds.positionAfter_le hi h

theorem groupUsable_iff {w : List T} {i : Nat} {g : Alternating.Universal Q T Γ} {γ : Γ} :
    groupUsable w i g γ = true ↔
      ∀ t ∈ g.members, t.source = g.source ∧ t.pop = [γ] ∧ readsAt w i t = true :=
  Proofs.Computability.Pds.groupUsable_iff

theorem mem_rules_iff {m : Alternating.Machine Q T Γ} {w : List T} {r : Rule (Q × Nat) Γ} :
    r ∈ (ofMachine m w).rules ↔
      ∃ i, i ≤ w.length ∧
        ((∃ t ∈ m.existential, existRule? w i t = some r) ∨
          ∃ g ∈ m.universal, groupRule? w i g = some r) :=
  Proofs.Computability.Pds.mem_rules_iff

/-- **The input position is bounded.** Every position the compiled rules mention is at most
`w.length`, so the control uses at most `w.length + 1` positions: a transition that reads
is kept only where the word has that letter, and there is no such position at `w.length`. -/
theorem position_le_of_mem_rules {m : Alternating.Machine Q T Γ} {w : List T}
    {r : Rule (Q × Nat) Γ} (hr : r ∈ (ofMachine m w).rules) :
    r.source.2 ≤ w.length ∧ ∀ tg ∈ r.targets, tg.location.2 ≤ w.length :=
  Proofs.Computability.Pds.position_le_of_mem_rules hr

/-- **A size bound on the compiled system**: at most one rule per existential transition or
universal group and per position. This counts rules; it is not a cost model and no
statement here bounds the time to build or to solve the system. -/
theorem length_rules_le (m : Alternating.Machine Q T Γ) (w : List T) :
    (ofMachine m w).rules.length ≤
      (w.length + 1) * (m.existential.length + m.universal.length) :=
  Proofs.Computability.Pds.length_rules_le m w

/-- Each compiled rule branches into one target per existential transition, or one per
member of the universal group it came from. -/
theorem length_targets_of_mem_rules {m : Alternating.Machine Q T Γ} {w : List T}
    {r : Rule (Q × Nat) Γ} (hr : r ∈ (ofMachine m w).rules) :
    r.targets.length = 1 ∨
      ∃ g ∈ m.universal, r.targets.length = g.members.length := by
  obtain ⟨i, -, hcase⟩ := mem_rules_iff.1 hr
  rcases hcase with ⟨t, -, ht⟩ | ⟨g, hg, hg'⟩
  · obtain ⟨γ, -, -, rfl⟩ := Proofs.Computability.Pds.of_existRule?_eq_some ht
    exact Or.inl rfl
  · obtain ⟨γ, -, -, rfl⟩ := Proofs.Computability.Pds.of_groupRule?_eq_some hg'
    exact Or.inr ⟨g, hg, by simp⟩

/-! ### The correspondence

Both directions, for every position in range, every stack and every final condition. -/

theorem reaches_of_accepts {m : Alternating.Machine Q T Γ} {w : List T}
    {accept : Pushdown.Config Q T Γ → Prop} (hpop : PopsOne m) {c : Pushdown.Config Q T Γ}
    (h : m.Accepts accept c) (i : Nat) (hi : i ≤ w.length) (hinput : c.input = w.drop i) :
    (ofMachine m w).Reaches (target m w accept) (configAt c.state i c.stack) :=
  Proofs.Computability.Pds.reaches_of_accepts hpop h i hi hinput

theorem accepts_of_reaches {m : Alternating.Machine Q T Γ} {w : List T}
    {accept : Pushdown.Config Q T Γ → Prop} {c : Pds.Config (Q × Nat) Γ}
    (h : (ofMachine m w).Reaches (target m w accept) c) :
    m.Accepts accept (machineConfig w c) :=
  Proofs.Computability.Pds.accepts_of_reaches h

/-- **The reduction is correct.** For a machine whose transitions pop one symbol, a word
`w` and any position `i ≤ w.length`, the compiled alternating pushdown system reaches the
target set from `(q, i)` with a given stack exactly when the automaton accepts from the
corresponding configuration. The input is gone: no rule carries a read label. -/
theorem reaches_iff_accepts {m : Alternating.Machine Q T Γ} {w : List T}
    {accept : Pushdown.Config Q T Γ → Prop} (hpop : PopsOne m) {q : Q} {i : Nat}
    {stack : List Γ} (hi : i ≤ w.length) :
    (ofMachine m w).Reaches (target m w accept) (configAt q i stack) ↔
      m.Accepts accept ⟨q, w.drop i, stack⟩ :=
  Proofs.Computability.Pds.reaches_iff_accepts hpop hi

/-- **Full-input acceptance of a fixed word is alternating pushdown-system
reachability.** -/
theorem reaches_iff_acceptsWith {m : Alternating.Machine Q T Γ} {w : List T}
    {accept : Pushdown.Config Q T Γ → Prop} (hpop : PopsOne m) :
    (ofMachine m w).Reaches (target m w accept)
        (configAt m.start 0 m.initialStack) ↔
      m.AcceptsWith accept w :=
  Proofs.Computability.Pds.reaches_iff_acceptsWith hpop

omit [DecidableEq Q] [DecidableEq T] [DecidableEq Γ] in
/-- What the target set is: the automaton's final condition at the configuration the
location and stack denote, or a vacuous acceptance through an empty universal group. -/
theorem target_iff {m : Alternating.Machine Q T Γ} {w : List T}
    {accept : Pushdown.Config Q T Γ → Prop} {c : Pds.Config (Q × Nat) Γ} :
    target m w accept c ↔
      accept (machineConfig w c) ∨
        (⟨c.location.1, []⟩ : Alternating.Universal Q T Γ) ∈ m.universal := Iff.rfl

omit [DecidableEq Q] [DecidableEq T] [DecidableEq Γ] in
/-- **The full-input convention, in the compiled system.** When the final condition
requires the whole word read — as `Config.Read` and every final condition built from it
does — a target configuration that is not a vacuous acceptance sits at a position at least
`w.length`, so every branch has read the word to its end. -/
theorem position_of_target_of_read {m : Alternating.Machine Q T Γ} {w : List T}
    {accept : Pushdown.Config Q T Γ → Prop} (hread : ∀ c, accept c → c.input = [])
    {c : Pds.Config (Q × Nat) Γ} (h : target m w accept c) :
    w.length ≤ c.location.2 ∨
      (⟨c.location.1, []⟩ : Alternating.Universal Q T Γ) ∈ m.universal := by
  rcases h with hacc | hg
  · exact Or.inl (by simpa using List.drop_eq_nil_iff.1 (hread _ hacc))
  · exact Or.inr hg

end Reduction

end Silmaril.Computability.Pds
