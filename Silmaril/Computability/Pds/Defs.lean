module

public import Silmaril.Computability.Pushdown.Alternating.Thms

/-!
# Alternating pushdown systems, and full-input acceptance as reachability

An *alternating pushdown system* is the input-free, single-symbol-pop device that
alternating reachability analysis is stated for: a finite set of rules
`⟨p, γ⟩ ↪ {⟨p₁, w₁⟩, …, ⟨pₙ, wₙ⟩}`, each of which replaces the stack top `γ` by every one of
the words `wᵢ` *at once*, branching universally into the `n` successors. The existential
choice is which rule to use. This is the model of Bouajjani, Esparza and Maler
(*Reachability Analysis of Pushdown Automata: Application to Model-Checking*, CONCUR 1997,
LNCS 1243, 135–150) and of Cachat (*Symbolic Strategy Synthesis for Games on Pushdown
Graphs*, ICALP 2002), in the form used for alternating reachability.

`System.Reaches s target c` is the relation written `c ⟹ C` there, with `target` the set
`C`: a **finite** AND-tree rooted at `c`, each of whose internal nodes applies one rule and
branches into all of that rule's targets, and each of whose leaves lies in `C`. Being an
inductive predicate it is the least such relation, so an infinite computation reaches
nothing. The literature's `c ⟹ C` asks for an exact leaf set; `Reaches s target c` is
`∃ C' ⊆ C, c ⟹ C'`, which is the form reachability *queries* take and the form a saturation
algorithm answers.

Two conventions line up with
[`Silmaril.Computability.Pushdown.Alternating`](../Pushdown/Alternating/Defs.lean) exactly:

* a rule with **no** targets makes `Reaches` hold outright — it is the vacuous universal
  branch, and in the literature it is the rule `⟨p, γ⟩ ↪ ∅`, for which `⟨p, γv⟩ ⟹ ∅ ⊆ C`;
* a configuration that is not in `target` and at which no rule applies reaches nothing —
  a dead end rejects, and in particular a rule one of whose targets dead-ends fails as a
  whole rather than being vacuously satisfied.

## The reduction

`ofMachine m w` compiles an alternating pushdown automaton together with **one fixed word**
`w` into an alternating pushdown system. The input is eliminated by baking the head
position into the control: a location is a pair `(q, i)` of a machine state and the number
of letters read, and `Thms.position_le_of_mem_rules` proves every position the rules mention
is at most `w.length`, so the control uses at most `w.length + 1` positions. A transition
that reads `a` is kept only at the positions `i` where `w[i]? = some a`, and it moves to
position `i + 1`; an ε-move stays at `i`. No rule carries a read label.

`Thms.reaches_iff_accepts` proves the correspondence in both directions, for every position
`i ≤ w.length`, every stack and every final condition. The vacuous universal branch is
carried by the *target set* rather than by a rule, because a rule of a standard alternating
pushdown system must pop a symbol while an empty group of the automaton applies to the
empty stack too; `target` therefore has the empty-group disjunct, and
`Thms.target_iff` spells that out.

The reduction is stated for machines all of whose transitions pop exactly one stack symbol
(`Machine.PopsOne`), which is the classical pushdown transition shape and the shape an
alternating pushdown system has. **The normalization of the generalized pop is not proved
here**; see [docs/projects/computability/alternating-pushdown-systems.md](../../../docs/projects/computability/alternating-pushdown-systems.md)
for exactly what remains, and note that nothing in this module states a cost, a
polynomial-time reduction, or any relation to a complexity class.
-/

@[expose] public section

namespace Silmaril.Computability.Pds

open Silmaril.Computability.Pushdown

universe u v

variable {P : Type u} {Γ : Type v}

/-! ## The model -/

/-- One target of a rule: the location to enter and the word to push in place of the
popped symbol. -/
structure Target (P : Type u) (Γ : Type v) where
  /-- The control location this branch enters. -/
  location : P
  /-- The word this branch pushes in place of the popped symbol, top of stack first. -/
  push : List Γ
  deriving DecidableEq, Repr

/-- A rule `⟨source, pop⟩ ↪ targets`: with `pop` on top of the stack at `source`, the
system branches into **every** target at once. A rule with no targets is the vacuous
universal branch. -/
structure Rule (P : Type u) (Γ : Type v) where
  /-- The control location the rule fires at. -/
  source : P
  /-- The single stack symbol the rule pops. -/
  pop : Γ
  /-- The branches, all of which must be taken. -/
  targets : List (Target P Γ)
  deriving DecidableEq, Repr

/-- An alternating pushdown system: a finite list of rules. -/
structure System (P : Type u) (Γ : Type v) where
  /-- The rules, as finite data. -/
  rules : List (Rule P Γ)
  deriving Repr

/-- A configuration: a control location and a stack, top of stack first. -/
structure Config (P : Type u) (Γ : Type v) where
  /-- The control location. -/
  location : P
  /-- The stack, top of stack first. -/
  stack : List Γ
  deriving DecidableEq, Repr

/-- `s.Reaches target c`: a finite AND-tree from `c` all of whose leaves lie in `target`.
This is the alternating reachability relation `c ⟹ C` with `C` the set `target` cuts out,
read as a query (`∃ C' ⊆ C, c ⟹ C'`). -/
inductive System.Reaches (s : System P Γ) (target : Config P Γ → Prop) :
    Config P Γ → Prop
  /-- A leaf: the configuration is already in the target set. -/
  | leaf {c : Config P Γ} (h : target c) : System.Reaches s target c
  /-- A rule fires: its popped symbol is on top of the stack, and every one of its targets
  reaches the target set. With `r.targets = []` the obligation is empty. -/
  | rule {c : Config P Γ} (r : Rule P Γ) (hr : r ∈ s.rules) (hsource : r.source = c.location)
      (rest : List Γ) (hstack : c.stack = r.pop :: rest)
      (hsucc : ∀ tg ∈ r.targets,
        System.Reaches s target ⟨tg.location, tg.push ++ rest⟩) :
      System.Reaches s target c

/-- The locations a system mentions: the sources of its rules and the locations of their
targets. -/
def System.locations (s : System P Γ) : List P :=
  s.rules.flatMap fun r => r.source :: r.targets.map Target.location

/-- The stack symbols a system mentions. -/
def System.stackSymbols (s : System P Γ) : List Γ :=
  s.rules.flatMap fun r => r.pop :: r.targets.flatMap Target.push

/-! ## The class the reduction is stated for -/

variable {Q : Type u} {T : Type v}

/-- Every transition pops exactly one stack symbol, as a classical pushdown transition and
an alternating pushdown system rule do. This is a restriction on the machine, not a claim
that the generalized pop can be normalized away. -/
def PopsOne (m : Alternating.Machine Q T Γ) : Prop :=
  ∀ t ∈ m.transitions, ∃ γ, t.pop = [γ]

/-! ## The reduction of full-input acceptance for a fixed word -/

section Reduction

variable [DecidableEq Q] [DecidableEq T] [DecidableEq Γ]

/-- Whether the transition can read at position `i` of `w`: an ε-move always can, and a
transition reading `a` can exactly where `w` has an `a`. -/
def readsAt (w : List T) (i : Nat) (t : Transition Q T Γ) : Bool :=
  match t.read with
  | none => true
  | some a => w[i]? == some a

/-- The position the head is at after the transition fires at position `i`. -/
def positionAfter (i : Nat) (t : Transition Q T Γ) : Nat :=
  if t.read.isNone then i else i + 1

/-- The target a transition becomes at position `i`: its own target state paired with the
position after it, pushing what it pushes. -/
def targetAt (i : Nat) (t : Transition Q T Γ) : Target (Q × Nat) Γ :=
  { location := (t.target, positionAfter i t), push := t.push }

/-- The single stack symbol a transition pops, if it pops exactly one. -/
def popSymbol? (t : Transition Q T Γ) : Option Γ :=
  match t.pop with
  | [γ] => some γ
  | _ => none

/-- The rule an existential transition becomes at position `i`, if it pops a single symbol
and can read there. -/
def existRule? (w : List T) (i : Nat) (t : Transition Q T Γ) :
    Option (Rule (Q × Nat) Γ) :=
  (popSymbol? t).bind fun γ =>
    if readsAt w i t then some ⟨(t.source, i), γ, [targetAt i t]⟩ else none

/-- Whether every member of the group is usable at position `i` against the popped symbol
`γ`: it leaves the group's own source, pops that same single symbol, and can read there.
These are exactly the conditions under which the group is usable in the automaton. -/
def groupUsable (w : List T) (i : Nat) (g : Alternating.Universal Q T Γ) (γ : Γ) : Bool :=
  g.members.all fun t => t.source == g.source && t.pop == [γ] && readsAt w i t

/-- The rule a universal branching group becomes at position `i`. The popped symbol is read
off the first member, and every member must agree with it. A group with no members
contributes **no rule**: it is carried by the target set instead, because a rule of an
alternating pushdown system must pop a symbol. -/
def groupRule? (w : List T) (i : Nat) (g : Alternating.Universal Q T Γ) :
    Option (Rule (Q × Nat) Γ) :=
  (g.members.head?.bind popSymbol?).bind fun γ =>
    if groupUsable w i g γ then
      some ⟨(g.source, i), γ, g.members.map (targetAt i)⟩
    else
      none

/-- The alternating pushdown system of a machine and **one fixed word**: the input is gone,
and the head position rides in the control location. -/
def ofMachine (m : Alternating.Machine Q T Γ) (w : List T) : System (Q × Nat) Γ :=
  { rules :=
      (List.range (w.length + 1)).flatMap fun i =>
        m.existential.filterMap (existRule? w i) ++
          m.universal.filterMap (groupRule? w i) }

/-- The target set of the reachability query: either the machine's final condition holds at
the configuration the location and stack denote, or the machine accepts there vacuously
through an empty universal group. The second disjunct is where the empty group goes. -/
def target (m : Alternating.Machine Q T Γ) (w : List T)
    (accept : Pushdown.Config Q T Γ → Prop) (c : Config (Q × Nat) Γ) : Prop :=
  accept ⟨c.location.1, w.drop c.location.2, c.stack⟩ ∨
    (⟨c.location.1, []⟩ : Alternating.Universal Q T Γ) ∈ m.universal

/-- The system configuration a machine state, head position and stack denote. -/
def configAt (q : Q) (i : Nat) (stack : List Γ) : Config (Q × Nat) Γ := ⟨(q, i), stack⟩

/-- The machine configuration a location and stack denote, for the word `w`. -/
def machineConfig (w : List T) (c : Config (Q × Nat) Γ) : Pushdown.Config Q T Γ :=
  ⟨c.location.1, w.drop c.location.2, c.stack⟩

end Reduction

end Silmaril.Computability.Pds
