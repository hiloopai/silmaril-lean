module

public import Silmaril.Logic.Modal.Thms

@[expose] public section

/-! # The propositional language of Isabelle2026 `Sequents/Modal0.thy` -/

namespace Silmaril.Logic.Isabelle.Logics.Modal0

open CategoryTheory

/-- Primitive propositional constants of LK0 and the two unary constants of Modal0. -/
inductive Form (A : Type)
  | atom (a : A)
  | bot
  | neg (p : Form A)
  | conj (p q : Form A)
  | disj (p q : Form A)
  | imp (p q : Form A)
  | box (p : Form A)
  | dia (p : Form A)
  deriving DecidableEq, Repr

abbrev atoms : Modal.Signature := ⟨Nat⟩
abbrev Formula := Form Nat
abbrev Context := List Formula

namespace Form

variable {A : Type}

def top : Form A := .imp .bot .bot
def iff (p q : Form A) := conj (imp p q) (imp q p)
def strimp (p q : Form A) := box (imp p q)
def streqv (p q : Form A) := conj (strimp p q) (strimp q p)

variable {S T : Modal.Signature}

/-- Expand the extra connectives into the repository's modal K syntax. -/
def lower : Form S.Atom → Modal.Formula S
  | .atom a => .atom a
  | .bot => .bot
  | .neg p => .imp p.lower .bot
  | .conj p q => .imp (.imp p.lower (.imp q.lower .bot)) .bot
  | .disj p q => .imp (.imp p.lower .bot) q.lower
  | .imp p q => .imp p.lower q.lower
  | .box p => .box p.lower
  | .dia p => .imp (.box (.imp p.lower .bot)) .bot

/-- The common primitive fragment, without any expansion. -/
def embed : Modal.Formula S → Form S.Atom
  | .atom a => .atom a
  | .bot => .bot
  | .imp p q => .imp (embed p) (embed q)
  | .box p => .box (embed p)

def map (f : S ⟶ T) : Form S.Atom → Form T.Atom
  | .atom a => .atom (f a)
  | .bot => .bot
  | .neg p => .neg (p.map f)
  | .conj p q => .conj (p.map f) (q.map f)
  | .disj p q => .disj (p.map f) (q.map f)
  | .imp p q => .imp (p.map f) (q.map f)
  | .box p => .box (p.map f)
  | .dia p => .dia (p.map f)

/-- Direct semantics, including existential accessibility for diamond. -/
def holds (M : Modal.Model S) : Form S.Atom → M.World → Prop
  | .atom a, w => M.valuation a w
  | .bot, _ => False
  | .neg p, w => ¬ p.holds M w
  | .conj p q, w => p.holds M w ∧ q.holds M w
  | .disj p q, w => p.holds M w ∨ q.holds M w
  | .imp p q, w => p.holds M w → q.holds M w
  | .box p, w => ∀ v, M.accessible w v → p.holds M v
  | .dia p, w => ∃ v, M.accessible w v ∧ p.holds M v

/-- A single formula representing an ordered, multiple-conclusion sequent. -/
def sequent (L R : List (Form A)) : Form A :=
  .imp (L.foldr conj top) (R.foldr disj .bot)

end Form

/-- The three independent Kripke frame classes. -/
inductive Frame
  | t | s4 | s43
  deriving DecidableEq

/-- Weak connectedness only compares two successors of a common predecessor. -/
def Connected {W : Type} (R : W → W → Prop) : Prop :=
  ∀ w u v, R w u → R w v → R u v ∨ R v u

def Frame.admits {W : Type} (k : Frame) (R : W → W → Prop) : Prop :=
  (∀ w, R w w) ∧ (k ≠ .t → ∀ w u v, R w u → R u v → R w v) ∧
    (k = .s43 → Connected R)

/-- The point witnesses nonemptiness. Sequent premises are evaluated at all worlds. -/
abbrev Model (k : Frame) := {M : Modal.Model atoms // k.admits M.accessible}

end Silmaril.Logic.Isabelle.Logics.Modal0
