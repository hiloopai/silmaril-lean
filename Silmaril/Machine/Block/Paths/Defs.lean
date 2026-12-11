module

public import Silmaril.Machine.Block
public import Silmaril.Semantics.Region.Semantic.Defs

/-! # Instruction paths and regions in one fixed decoded image -/

@[expose] public section
namespace Silmaril.Machine.Block.Paths

variable {S A L I E T B R : Type}

/-- The payload can include the observable terminal state, including handler state. -/
inductive Terminal (T : Type) where
  | fault : T → Terminal T
  | stop : T → Terminal T
  | unsupported : T → Terminal T

abbrev Outcome (S T : Type) := Except (Terminal T) S

/-- Ordered events, including those of a failing instruction. No run is distinct from
any explicit terminal. The relation need not be total or deterministic. -/
abbrev Op (S E T : Type) := S → List E → Outcome S T → Prop

def idle : Op S E T := fun s es y => es = [] ∧ y = .ok s

/-- Expose the state at the cut. Only normal retirement invokes the right operation. -/
def seq (p q : Op S E T) : Op S E T := fun s es y =>
  (∃ t xs ys, p s xs (.ok t) ∧ q t ys y ∧ es = xs ++ ys) ∨
  (∃ k, p s es (.error k) ∧ y = .error k)

def sequence {K : Type} (op : K → Op S E T) : List K → Op S E T
  | [] => idle
  | k :: ks => seq (op k) (sequence op ks)

/-- Project an ordered log to an effect predicate, e.g. successful writes to a location. -/
def effects {X : Type} (observes : E → X → Prop) (es : List E) (x : X) : Prop :=
  ∃ e ∈ es, observes e x

structure Occurrence (L I : Type) where
  label : L
  inst : I
  bytes : Nat

/-- Assembly source for a supported block id. Entries into a suffix can have their own id. -/
structure Source (L I : Type) where
  head : Occurrence L I
  tail : List (Occurrence L I)

def Source.code (b : Source L I) := b.head :: b.tail

/-- The address abstraction may be many-to-one. The concrete PC stays in the state.
The adapter supplies address arithmetic, decoded starts and instruction outcomes. -/
structure ISA (S A L I E T : Type) where
  pc : S → A
  label : A → L
  advance : A → Nat → A
  image : A → Option (I × Nat)
  step : I → Nat → Op S E T

namespace ISA

variable (M : ISA S A L I E T)

def here (s : S) : L := M.label (M.pc s)

/-- The occurrence at this concrete instruction start, if supplied by the image. -/
def decoded (a : A) : Option (Occurrence L I) :=
  (M.image a).map fun (i, n) => ⟨M.label a, i, n⟩

/-- A missing decode has no rule. A decoded but unsupported instruction can report
`Terminal.unsupported` through `step`. -/
def dispatch : Op S E T := fun s =>
  match M.image (M.pc s) with
  | none => fun _ _ => False
  | some (i, n) => M.step i n s

def steps : Nat → Op S E T
  | 0 => idle
  | n + 1 => seq M.dispatch (steps n)

def occurrence (o : Occurrence L I) : Op S E T := fun s es y =>
  M.here s = o.label ∧ M.step o.inst o.bytes s es y

def blocks (src : B → Source L I) (b : B) : Op S E T :=
  sequence M.occurrence (src b).code

/-- Pointwise certificate. Quantify over the admitted inputs to certify a family.
Every possible normal successor must establish the next cut or the final postcondition.
At internal cuts, label agreement alone cannot replace concrete fallthrough. -/
def Valid (post : S → Prop) : List (Occurrence L I) → S → Prop
  | [], s => post s
  | o :: rest, s =>
    M.here s = o.label ∧ M.image (M.pc s) = some (o.inst, o.bytes) ∧ 0 < o.bytes ∧
    ∀ es t, M.step o.inst o.bytes s es (.ok t) →
      (rest ≠ [] → M.pc t = M.advance (M.pc s) o.bytes) ∧ Valid post rest t

end ISA

/-- Reuse first-exit semantics on tagged outcomes. Terminals have no PC or successors.
They cross the lifted boundary carrying their last events and remain tagged. -/
def system (here : S → L) (op : Op S E T) :
    Semantics.Region.TransitionSystem (Outcome S T) (Option L) E (Terminal T) where
  pc := fun y => match y with | .ok s => some (here s) | .error _ => none
  step := fun y => match y with | .ok s => op s | .error _ => fun _ _ => False
  halt := fun y k => y = .error k

def inside (support : L → Prop) : Option L → Prop
  | some l => support l
  | none => False

def first (here : S → L) (support : L → Prop) (op : Op S E T) : Op S E T :=
  fun s => Semantics.Region.FirstExit (system here op) (inside support) (.ok s)

/-- Support includes block interiors. Routing is used only at admitted block entries. -/
structure Region (S L B : Type) where
  support : L → Prop
  admit : S → Prop
  route : L → B
  rank : L → Nat

namespace ISA

variable (M : ISA S A L I E T) (src : B → Source L I)

/-- All source starts are internal, so an expansion cannot leave and reenter unnoticed.
Internal block transfers must reestablish admission and strictly descend in label rank. -/
def Wired (r : Region S L B) : Prop :=
  ∀ s, r.admit s →
    let code := (src (r.route (M.here s))).code
    (∀ o ∈ code, r.support o.label) ∧
    M.Valid (fun t => r.support (M.here t) →
      r.admit t ∧ r.rank (M.here t) < r.rank (M.here s)) code s

def routed (r : Region S L B) : Op S E T := fun s =>
  M.blocks src (r.route (M.here s)) s

/-- RegionId-indexed family, restricted to admitted entries. -/
def regions (rs : R → Region S L B) (id : R) : Op S E T := fun s es y =>
  (rs id).admit s ∧ first M.here (rs id).support (M.routed src (rs id)) s es y

/-- The support and admission obligations of `Wired`, with no rank condition. -/
def Closed (r : Region S L B) : Prop :=
  ∀ s, r.admit s →
    let code := (src (r.route (M.here s))).code
    (∀ o ∈ code, r.support o.label) ∧
    M.Valid (fun t => r.support (M.here t) → r.admit t) code s

/-- Complete internal blocks followed by a proper (possibly empty) source prefix.
The next occurrence is exposed even if it has no successor. -/
def AtCut (r : Region S L B) (s : S) (es : List E) (t : S) (o : Occurrence L I) : Prop :=
  ∃ u xs ys pre rest,
    Semantics.Region.Inside (system M.here (M.routed src r)) (inside r.support)
      (.ok s) xs (.ok u) ∧
    (src (r.route (M.here u))).code = pre ++ o :: rest ∧
    sequence M.occurrence pre u ys (.ok t) ∧ es = xs ++ ys

/-- A finite run to an occurrence with no rule, including no terminal rule. -/
def regionsBlocked (rs : R → Region S L B) (id : R) (s : S) (es : List E) (t : S) : Prop :=
  (rs id).admit s ∧ ∃ o, M.AtCut src (rs id) s es t o ∧ ∀ xs y, ¬ M.occurrence o t xs y

end ISA

/-- The normal states and per-step event lists witnessing internal divergence. -/
structure Execution (S E : Type) where
  state : Nat → S
  events : Nat → List E

namespace Execution

structure Within (here : S → L) (U : L → Prop) (op : Op S E T)
    (s : S) (x : Execution S E) : Prop where
  start : x.state 0 = s
  internal : ∀ n, U (here (x.state n))
  step : ∀ n, op (x.state n) (x.events n) (.ok (x.state (n + 1)))

/-- Events from `k` successive steps starting at `i`. -/
def log (x : Execution S E) (i : Nat) : Nat → List E
  | 0 => []
  | k + 1 => x.events i ++ x.log (i + 1) k

/-- All finite prefixes of the observable word, including cuts within a step's log. -/
def prefixes (x : Execution S E) (es : List E) : Prop :=
  ∃ n, es <+: x.log 0 n

def SilentAfter (x : Execution S E) (es : List E) : Prop :=
  ∃ n, x.log 0 n = es ∧ ∀ m, n ≤ m → x.events m = []

def InfinitelyVisible (x : Execution S E) : Prop :=
  ∀ n, ∃ m, n ≤ m ∧ x.events m ≠ []

end Execution

namespace ISA

variable (M : ISA S A L I E T) (src : B → Source L I)

/-- Exact instruction indices, states and ordered events at successive routed boundaries. -/
structure Groups (r : Region S L B) (blocks pc : Execution S E) (cut : Nat → Nat) : Prop where
  zero : cut 0 = 0
  next : ∀ n, cut (n + 1) = cut n + (src (r.route (M.here (blocks.state n)))).code.length
  state : ∀ n, pc.state (cut n) = blocks.state n
  events : ∀ n, pc.log (cut n) (src (r.route (M.here (blocks.state n)))).code.length =
    blocks.events n

/-- Infinite internal runs indexed by RegionId and their observable word.
One run must witness the entire prefix set. -/
def regionsInfinite (rs : R → Region S L B) (id : R) (s : S) (word : List E → Prop) : Prop :=
  (rs id).admit s ∧ ∃ x, Execution.Within M.here (rs id).support (M.routed src (rs id)) s x ∧
    x.prefixes = word

end ISA
end Silmaril.Machine.Block.Paths
