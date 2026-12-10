module

public import Silmaril.Logic.Isabelle.Logics.LK0.FirstOrder.Thms
public import Silmaril.Logic.Isabelle.Logics.FOL.Semantics.Thms
public import Silmaril.Logic.Consequence.FirstOrder.Derivation.Thms

/-! # The ordinary first-order language inside LK0 -/

@[expose] public section

namespace Silmaril.Logic.Isabelle.Logics.LK0.Native

open Institution.Examples
open Consequence.FirstOrder

def term {k} : UFOL.Term signature k → Term k
  | .var i => .var i
  | .app s args => .app s fun i => term (args i)

def formula : {k : ℕ} → UFOL.Formula signature k → Formula k
  | _, .eq a b => .eq (term a) (term b)
  | _, .rel s args => .rel s fun i => term (args i)
  | k, .tt => (ops k).top
  | _, .not p => .neg (formula p)
  | _, .and p q => .conj (formula p) (formula q)
  | _, .all p => .all (formula p)

abbrev judgment (j : ND.Seq signature) : FirstOrder.Judgment :=
  FirstOrder.seq [] (j.ctx.map formula) [formula j.goal]

def ordinary : {t : Kind} → {k : ℕ} → Expr t k → Prop
  | _, _, .var _ | _, _, .bot => True
  | _, _, .app _ args | _, _, .rel _ args => ∀ i, ordinary (args i)
  | _, _, .the _ => False
  | _, _, .eq a b => ordinary a ∧ ordinary b
  | _, _, .neg p | _, _, .all p | _, _, .ex p => ordinary p
  | _, _, .conj p q | _, _, .disj p q | _, _, .imp p q => ordinary p ∧ ordinary q

abbrev Object : Kind → ℕ → Type
  | .term => FOL.Term
  | .form => FOL.Formula

/-- Only description-free syntax can be read back this way. Isabelle/FOL uses
implication to falsity for negation. -/
def read : {t : Kind} → {k : ℕ} → (e : Expr t k) → ordinary e → Object t k
  | _, _, .var i, _ => .var i
  | _, _, .app s args, h => .app s fun i => read (args i) (h i)
  | _, _, .the _, h => False.elim h
  | _, _, .eq a b, h => .eq (read a h.1) (read b h.2)
  | _, _, .rel s args, h => .rel s fun i => read (args i) (h i)
  | _, _, .bot, _ => .bot
  | _, _, .neg p, h => .neg (read p h)
  | _, _, .conj p q, h => .conj (read p h.1) (read q h.2)
  | _, _, .disj p q, h => .disj (read p h.1) (read q h.2)
  | _, _, .imp p q, h => .imp (read p h.1) (read q h.2)
  | _, _, .all p, h => .all (read p h)
  | _, _, .ex p, h => .ex (read p h)

def eval (M : Model) {k} (ρ : Fin k → M.carrier) : {t : Kind} → Object t k → Expr.Value M t
  | .term, a => FOL.eval (FOL.models M) ρ a
  | .form, p => FOL.holds (FOL.models M) ρ p

instance (n : ℕ) : DecidableEq (signature.Op n) := inferInstanceAs (DecidableEq ℕ)
instance (n : ℕ) : DecidableEq (signature.Rel n) := inferInstanceAs (DecidableEq ℕ)

end Silmaril.Logic.Isabelle.Logics.LK0.Native
