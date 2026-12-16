module

public import Silmaril.SSA.SSAClosure.Semantics.Thms

/-!
# Execution paths for Neel Krishnaswami's typed ordinary SSA

New operational semantics for the closure compiler. See
`NOTICES/KrishnaswamiSSA` and `docs/projects/compilers/ssa-closure-paths.md`.
-/

@[expose] public section

namespace SSA.Closure.Paths

variable {M : Schema} (I : Runtime M)

/-- A primitive invocation records the opcode and exact typed operand. -/
abbrev Query := (f : M.EOp) × I.val (M.esrc f)
abbrev Reply (q : Query I) := {y : I.val (M.etrg q.1) // y ∈ I.effectOp q.1 q.2}
abbrev Event := (q : Query I) × Reply I q

/-- A silent internal transfer or a completed primitive. -/
abbrev Action := Option (Event I)
abbrev Word := List (Action I)

inductive Head (I : Runtime M) (Z : Type) where
  | invalid
  | ret (v : Z)
  | jump
  | ask (q : Query I)

/-- Observe the next control action after a given prefix.
Recording replies makes prefix traversal unambiguous even for relations. -/
abbrev Process (Z : Type) := Word I → Head I Z

/-- Finite control within a block or within a source activation. -/
inductive Plan (I : Runtime M) (A : Type) where
  | done (a : A)
  | tick (p : Plan I A)
  | ask (q : Query I) (k : Reply I q → Plan I A)

variable {I} {A B Z : Type}

def Plan.bind : Plan I A → (A → Plan I B) → Plan I B
  | .done a, k => k a
  | .tick p, k => .tick (p.bind k)
  | .ask q p, k => .ask q (fun y => (p y).bind k)

namespace Process

def ret (z : Z) : Process I Z
  | [] => .ret z
  | _ :: _ => .invalid

def tick (p : Process I Z) : Process I Z
  | [] => .jump
  | none :: w => p w
  | some _ :: _ => .invalid

noncomputable def ask (q : Query I) (k : Reply I q → Process I Z) : Process I Z
  | [] => .ask q
  | none :: _ => .invalid
  | some ⟨q', y⟩ :: w =>
    letI := Classical.decEq (Query I)
    if h : q' = q then k (h ▸ y) w else .invalid

/-- Equality on all observations shorter than n. -/
def Agree (n : Nat) (p q : Process I Z) := ∀ w, w.length < n → p w = q w

def Near (n : Nat) (f g : A → Process I Z) := ∀ a, Agree n (f a) (g a)

/-- A block never inspects a future continuation before the current prefix. -/
def Causal (f : (A → Process I Z) → (B → Process I Z)) :=
  ∀ n k l, Near n k l → Near n (f k) (f l)

/-- Precede each recursive entry by a jump. One more unfolding than the
length of a prefix suffices to answer the corresponding observation. -/
def unfold (f : (A → Process I Z) → A → Process I Z) : Nat → A → Process I Z
  | 0 => fun _ _ => .invalid
  | n + 1 => fun a => tick (f (unfold f n) a)

def loop (f : (A → Process I Z) → A → Process I Z) (a : A) : Process I Z :=
  fun w => unfold f (w.length + 1) a w

end Process

noncomputable def Plan.run : Plan I A → (A → Process I Z) → Process I Z
  | .done a, k => k a
  | .tick p, k => Process.tick (p.run k)
  | .ask q p, k => Process.ask q (fun y => (p y).run k)

/-- A successful finite execution of a plan, with its exact ordered word. -/
inductive Plan.Exec : Plan I A → Word I → A → Prop
  | done (a : A) : Exec (.done a) [] a
  | tick {p w a} : Exec p w a → Exec (.tick p) (none :: w) a
  | ask {q k w a} (y : Reply I q) : Exec (k y) w a → Exec (.ask q k) (some ⟨q, y⟩ :: w) a

/-- A block returns an exit or the configuration at its internal target. -/
abbrev Machine (I : Runtime M) (A Z : Type) := A → Plan I (Z ⊕ A)

namespace Machine

variable (g : Machine I A Z)

noncomputable def openRun (k : A → Process I Z) (a : A) : Process I Z :=
  (g a).run (Sum.elim Process.ret k)

noncomputable def run : A → Process I Z := g.openRun (Process.loop g.openRun)

/-- Every successor requires a completed block and a real transfer. -/
def Step (a : A) (w : Word I) (b : A) := (g a).Exec w (.inr b)

def Forever (a : A) := ∃ x : Nat → A, x 0 = a ∧ ∀ n, ∃ w, g.Step (x n) w (x (n+1))

end Machine

end SSA.Closure.Paths
