module

public import Silmaril.Logic.Halting.Theory.Defs

@[expose] public section

namespace Silmaril.Logic.Halting.Theory

open Institution

universe u w m n d

/-- Conjunction and disjunction in the target language, with local truth laws and
proof-producing introduction rules for the stated inference system. -/
structure Connectives {P : Type u} {R : Room.{w, m, n}} (T : Theory.{u, w, m, n, d} P R) where
  conj : R.Sen → R.Sen → R.Sen
  disj : R.Sen → R.Sen → R.Sen
  sat_conj : ∀ M a b, R.Sat M (conj a b) ↔ R.Sat M a ∧ R.Sat M b
  sat_disj : ∀ M a b, R.Sat M (disj a b) ↔ R.Sat M a ∨ R.Sat M b
  conjIntro : ∀ {a b}, T.inference.Derivation a → T.inference.Derivation b →
    T.inference.Derivation (conj a b)
  disjIntroLeft : ∀ {a b}, T.inference.Derivation a → T.inference.Derivation (disj a b)
  disjIntroRight : ∀ {a b}, T.inference.Derivation b → T.inference.Derivation (disj a b)

end Silmaril.Logic.Halting.Theory
