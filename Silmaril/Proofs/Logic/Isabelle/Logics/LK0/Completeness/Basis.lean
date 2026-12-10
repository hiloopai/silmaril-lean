module

public import Silmaril.Proofs.Logic.Isabelle.Logics.LK0.Derivations.Structural
public import Silmaril.Logic.Isabelle.Logics.LK0.Completeness.Defs

/-! Reduction of the LK0 propositional connectives by sequent rules. -/

@[expose] public section

namespace Silmaril.Proofs.Logic.Isabelle.Logics.LK0.Completeness

open Silmaril.Logic.Isabelle.Logics.LK0
open Silmaril.Logic.Institution.Examples
open Derivations

variable {k : ℕ}

abbrev D {k} (h e : List (Formula k)) := proves [] h e
abbrev Both (p q : Formula k) := D [p] [q] ∧ D [q] [p]

variable {p q r s : Formula k} {h e : List (Formula k)}

theorem ident (p : Formula k) : D [p] [p] := basic (a := p) (.head _) (.head _)

theorem cut (d : D h [p]) (f : D [p] e) : D h e := detach d (weakL (by simp) f)

theorem trans (a : Both p q) (b : Both q r) : Both p r :=
  ⟨cut a.1 b.1, cut b.2 a.2⟩

theorem negL (d : D h (p :: e)) : D (.neg p :: h) e :=
  one (.notL [] p h e) (weakR (by grind) d)

theorem negR (d : D (p :: h) e) : D h (.neg p :: e) :=
  one (.notR h [] p e) (weakL (by grind) d)

theorem andL (d : D (p :: q :: h) e) : D (.conj p q :: h) e := one (.conjL [] p q h e) d

theorem andR (d : D h (p :: e)) (f : D h (q :: e)) : D h (.conj p q :: e) :=
  two (.conjR h [] p q e) d f

theorem orL (d : D (p :: h) e) (f : D (q :: h) e) : D (.disj p q :: h) e :=
  two (.disjL [] p q h e) d f

theorem orR (d : D h (p :: q :: e)) : D h (.disj p q :: e) := one (.disjR h [] p q e) d

theorem impL (d : D h (p :: e)) (f : D (q :: h) e) : D (.imp p q :: h) e :=
  two (.impL [] p q h e) (weakR (by grind) d) f

theorem impR (d : D (p :: h) (q :: e)) : D h (.imp p q :: e) :=
  one (.impR h [] p q e) (weakL (by grind) d)

theorem botL : D (.bot :: h) e := prop (.falseL [] h e) (by simp)

theorem top : D [] [(ops k).top] := impR (ident _)

theorem bot_basis : Both (.bot : Formula k) (.neg (ops k).top) :=
  ⟨botL, negL (weakR (by simp) top)⟩

private theorem contra (d : D [p] [q]) : D [.neg q] [.neg p] :=
  negR (weakL (by simp) (negL d))

theorem neg_congr (a : Both p q) : Both (.neg p) (.neg q) := ⟨contra a.2, contra a.1⟩

private theorem conj_map (d : D [p] [r]) (f : D [q] [s]) : D [.conj p q] [.conj r s] :=
  andL (andR (weakL (by simp) d) (weakL (by simp) f))

theorem conj_congr (a : Both p r) (b : Both q s) : Both (.conj p q) (.conj r s) :=
  ⟨conj_map a.1 b.1, conj_map a.2 b.2⟩

theorem disj_basis (p q : Formula k) : Both (.disj p q) (.neg (.conj (.neg p) (.neg q))) := by
  constructor
  · apply orL <;> apply negR <;> apply andL
    · exact weakL (by simp) (negL (ident p))
    · exact weakL (by simp) (negL (ident q))
  · apply orR
    apply negL
    exact andR (negR (weakR (by simp) (ident p))) (negR (weakR (by simp) (ident q)))

theorem imp_basis (p q : Formula k) : Both (.imp p q) (.neg (.conj p (.neg q))) := by
  constructor
  · apply negR
    apply andL
    have d : D [.imp p q, p, .neg q] [] :=
      impL (weakL (by simp) (ident p)) (weakL (by simp) (negL (ident q)))
    exact weakL (by simp) d
  · apply impR
    have d : D [.neg (.conj p (.neg q)), p] [q] :=
      negL (andR (weakR (by simp) (ident p)) (negR (weakL (by simp) (ident q))))
    exact weakL (by simp) d

end Silmaril.Proofs.Logic.Isabelle.Logics.LK0.Completeness
