module

public import Silmaril.Logic.Consequence.Derivation.Thms
public import Mathlib.Logic.Equiv.List

/-!
# Isabelle2026 ILL

`src/Sequents/ILL.thy` has three judgment forms. In particular, the context
relation is *directed*. Its rules are part of the calculus. Lists are never
identified by permutation, weakening or contraction in the syntax.
-/

@[expose] public section

namespace Silmaril.Logic.Isabelle.Logics.ILL

inductive Formula where
  | atom (i : ℕ)
  | tens (a b : Formula)
  | limp (a b : Formula)
  | bang (a : Formula)
  | lconj (a b : Formula)
  | ldisj (a b : Formula)
  | zero | top | eye
  deriving Repr, DecidableEq

def Formula.liff (a b : Formula) := tens (limp a b) (limp b a)
def Formula.aneg (a : Formula) := limp a zero

abbrev Context := List Formula

inductive Judgment where
  | seq (g : Context) (a : Formula)
  | ctx (f g : Context)
  | prom (todo moved : Context) (a : Formula)
  deriving Repr, DecidableEq

/-- Tagged coding of the concrete syntax, independent of any enumeration by choice. -/
def Formula.number : Formula → ℕ
  | .atom i => Nat.pair 0 i
  | .tens a b => Nat.pair 1 (Nat.pair a.number b.number)
  | .limp a b => Nat.pair 2 (Nat.pair a.number b.number)
  | .bang a => Nat.pair 3 a.number
  | .lconj a b => Nat.pair 4 (Nat.pair a.number b.number)
  | .ldisj a b => Nat.pair 5 (Nat.pair a.number b.number)
  | .zero => Nat.pair 6 0
  | .top => Nat.pair 7 0
  | .eye => Nat.pair 8 0

def contextNumber (g : Context) := Encodable.encode (g.map Formula.number)

def Judgment.number : Judgment → ℕ
  | .seq g a => Nat.pair 0 (Nat.pair (contextNumber g) a.number)
  | .ctx f g => Nat.pair 1 (Nat.pair (contextNumber f) (contextNumber g))
  | .prom g h a =>
      Nat.pair 2 (Nat.pair (contextNumber g) (Nat.pair (contextNumber h) a.number))

inductive Rule where
  | identity | zerol | derelict | contract | weaken | promote2 | promote1 | promote0
  | tensl | impr | conjr | conjll | conjlr | disjrl | disjrr | disjl | tensr | impl | cut
  | context1 | context2 | context3 | context4a | context4b | context5
  deriving DecidableEq, Repr

/-- All 25 released rule schemata, including the rotation in `weaken` and
the interleaved blocks in `cut`. -/
inductive Step : Rule → List Judgment → Judgment → Prop where
  | identity (p) : Step .identity [] (.seq [p] p)
  | zerol (g h a) : Step .zerol [] (.seq (g ++ .zero :: h) a)
  | derelict (f a g c) : Step .derelict [.seq (f ++ a :: g) c] (.seq (f ++ .bang a :: g) c)
  | contract (f a g c) :
      Step .contract [.seq (f ++ .bang a :: .bang a :: g) c] (.seq (f ++ .bang a :: g) c)
  | weaken (f g a c) : Step .weaken [.seq (f ++ g) c] (.seq (g ++ .bang a :: f) c)
  | promote2 (h b) : Step .promote2 [.prom [] h b] (.seq h (.bang b))
  | promote1 (a g h b) : Step .promote1 [.prom (.bang a :: g) h b] (.prom g (h ++ [.bang a]) b)
  | promote0 (g a) : Step .promote0 [.seq g a] (.prom g [] a)
  | tensl (h a b g c) : Step .tensl [.seq (h ++ a :: b :: g) c] (.seq (h ++ .tens a b :: g) c)
  | impr (a f b) : Step .impr [.seq (a :: f) b] (.seq f (.limp a b))
  | conjr (f a b) : Step .conjr [.seq f a, .seq f b] (.seq f (.lconj a b))
  | conjll (g a b h c) : Step .conjll [.seq (g ++ a :: h) c] (.seq (g ++ .lconj a b :: h) c)
  | conjlr (g a b h c) : Step .conjlr [.seq (g ++ b :: h) c] (.seq (g ++ .lconj a b :: h) c)
  | disjrl (g a b) : Step .disjrl [.seq g a] (.seq g (.ldisj a b))
  | disjrr (g a b) : Step .disjrr [.seq g b] (.seq g (.ldisj a b))
  | disjl (g a b h c) :
      Step .disjl [.seq (g ++ a :: h) c, .seq (g ++ b :: h) c] (.seq (g ++ .ldisj a b :: h) c)
  | tensr (f j g a b) :
      Step .tensr [.ctx (f ++ j) g, .seq f a, .seq j b] (.seq g (.tens a b))
  | impl (g f j h a b c) :
      Step .impl [.ctx (g ++ f) (j ++ h), .seq (b :: f) c, .seq g a] (.seq (j ++ .limp a b :: h) c)
  | cut (j₁ h₁ j₂ h₃ j₃ h₂ j₄ h₄ f a b) :
      Step .cut [.ctx (j₁ ++ h₁ ++ j₂ ++ h₃ ++ j₃ ++ h₂ ++ j₄ ++ h₄) f,
        .seq (h₁ ++ h₂ ++ h₃ ++ h₄) a, .seq (j₁ ++ j₂ ++ a :: (j₃ ++ j₄)) b] (.seq f b)
  | context1 (g) : Step .context1 [] (.ctx g g)
  | context2 (f g h a) :
      Step .context2 [.ctx (f ++ g) (h ++ .bang a :: g)] (.ctx (f ++ a :: g) (h ++ .bang a :: g))
  | context3 (f g h j a) :
      Step .context3 [.ctx (f ++ g) (h ++ j)] (.ctx (f ++ a :: g) (h ++ a :: j))
  | context4a (f h g a) : Step .context4a [.ctx f (h ++ g)] (.ctx f (h ++ .bang a :: g))
  | context4b (f h g a) : Step .context4b [.ctx (f ++ h) g] (.ctx (f ++ .bang a :: h) g)
  | context5 (f g h) : Step .context5 [.ctx (f ++ g) h] (.ctx (g ++ f) h)

def system : Silmaril.Consequence.DerivationSystem Judgment := ⟨Rule, Step⟩

/-- The companion system omits exactly one released rule. -/
def restricted : Silmaril.Consequence.DerivationSystem Judgment :=
  ⟨Rule, fun r ps c => r ≠ .context4b ∧ Step r ps c⟩

def inclusion : restricted.Hom system :=
  ⟨id, id, fun _ _ _ h => by simpa [system] using h.2⟩

/-- A nontrivial invariant of the released auxiliary judgments. Each
plain resource on the right must occur at least as often on the left. -/
def invariant (p : Formula) : Judgment → Prop
  | .seq _ _ => True
  | .ctx f g => (∀ a, p ≠ .bang a) → g.count p ≤ f.count p
  | .prom _ h _ => ∀ a ∈ h, ∃ b, a = .bang b

end Silmaril.Logic.Isabelle.Logics.ILL
