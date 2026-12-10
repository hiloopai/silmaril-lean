module

public import Silmaril.Logic.Isabelle.Logics.IFOL.Thms

/-! # A growing predicate on a two-world singleton-domain frame -/

@[expose] public section

namespace Silmaril.Logic.Isabelle.Logics.IFOL

/-- Worlds are `false` and its successor `true`. The constant domain
is a singleton, so terms coincide and quantifiers range over one object.
Atoms become true only at the upper world. -/
def forces : {k : ℕ} → Bool → FOL.Formula k → Prop
  | _, _, .eq .. => True
  | _, w, .rel .. => w = true
  | _, _, .bot => False
  | _, w, .conj P Q => forces w P ∧ forces w Q
  | _, w, .disj P Q => forces w P ∨ forces w Q
  | _, w, .imp P Q => ∀ v, w ≤ v → forces v P → forces v Q
  | _, w, .all P | _, w, .ex P => forces w P

/-- Validity of an entire local judgment at every world of this frame. -/
def valid (_ : Unit) (j : FOL.Seq) :=
  ∀ w, (∀ P ∈ j.ctx, forces w P) → forces w j.goal

/-- Double negation elimination for a nullary predicate. -/
def test : FOL.Seq :=
  let P : FOL.Formula 0 := .rel 0 (Fin.elim0 : Fin 0 → FOL.Term 0)
  ⟨0, [P.neg.neg], P⟩

end Silmaril.Logic.Isabelle.Logics.IFOL
