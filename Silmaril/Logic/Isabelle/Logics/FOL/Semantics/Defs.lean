module

public import Silmaril.Logic.Isabelle.Logics.FOL.Defs
public import Silmaril.Logic.Consequence.FirstOrder.Derivation.Defs

/-! # Tarski semantics and translations to and from the ordinary UFOL institution -/

@[expose] public section

namespace Silmaril.Logic.Isabelle.Logics.FOL

open Institution.Examples
universe u

/-- The universe-polymorphic version of a UFOL structure, allowing e.g. ZFSet carriers. -/
structure Model where
  carrier : Type u
  nonempty : Nonempty carrier
  op : ∀ {n}, ℕ → (Fin n → carrier) → carrier
  rel : ∀ {n}, ℕ → (Fin n → carrier) → Prop

/-- At the ordinary institution's universe there is no change of models. -/
def models : UFOL.Structure signature ≃ Model.{0} where
  toFun M := ⟨M.carrier, M.nonempty, M.op, M.rel⟩
  invFun M := ⟨M.carrier, M.nonempty, M.op, M.rel⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- First-order term evaluation on a possibly large carrier. -/
def eval (M : Model) {k} (η : Fin k → M.carrier) : Term k → M.carrier
  | .var i => η i
  | .app o ts => M.op o fun i => eval M η (ts i)

/-- Interpret each object connective directly. -/
def holds (M : Model) : {k : ℕ} → (Fin k → M.carrier) → Formula k → Prop
  | _, η, .eq a b => eval M η a = eval M η b
  | _, η, .rel r ts => M.rel r fun i => eval M η (ts i)
  | _, _, .bot => False
  | _, η, .conj P Q => holds M η P ∧ holds M η Q
  | _, η, .disj P Q => holds M η P ∨ holds M η Q
  | _, η, .imp P Q => holds M η P → holds M η Q
  | _, η, .all P => ∀ x, holds M (Fin.cons x η) P
  | _, η, .ex P => ∃ x, holds M (Fin.cons x η) P

/-- A sequent universally closes the implication from its local hypotheses. -/
def Seq.ValidIn (M : Model) (j : Seq) : Prop :=
  ∀ η, (∀ P ∈ j.ctx, holds M η P) → holds M η j.goal

/-- Detect the object constant False, independently of the free variables. -/
def Formula.isBot {k} : Formula k → Bool
  | .bot => true
  | _ => false

theorem Formula.isBot_iff {k} (P : Formula k) : P.isBot = true ↔ P = .bot := by
  cases P <;> simp [isBot]

/-- Classical expansion into UFOL's smaller primitive basis. Contract the
source definitions of truth and negation so UFOL syntax round-trips exactly. -/
def Formula.toUFOL : {k : ℕ} → Formula k → UFOL.Formula signature k
  | _, .eq a b => .eq a b
  | _, .rel r ts => .rel r ts
  | _, .bot => .not .tt
  | _, .conj P Q => .and P.toUFOL Q.toUFOL
  | _, .disj P Q => .not (.and (.not P.toUFOL) (.not Q.toUFOL))
  | _, .imp P Q =>
    if Q.isBot then (if P.isBot then .tt else .not P.toUFOL)
    else .not (.and P.toUFOL (.not Q.toUFOL))
  | _, .all P => .all P.toUFOL
  | _, .ex P => .not (.all (.not P.toUFOL))

/-- Expand truth and negation by the definitions in IFOL.thy. -/
def Formula.ofUFOL : {k : ℕ} → UFOL.Formula signature k → Formula k
  | _, .eq a b => .eq a b
  | _, .rel r ts => .rel r ts
  | _, .tt => .imp .bot .bot
  | _, .not P => (ofUFOL P).neg
  | _, .and P Q => .conj (ofUFOL P) (ofUFOL Q)
  | _, .all P => .all (ofUFOL P)

/-- The translation to the ordinary first-order natural deduction judgment. -/
def Seq.toUFOL (j : Seq) : Consequence.FirstOrder.ND.Seq signature :=
  ⟨j.k, j.ctx.map Formula.toUFOL, j.goal.toUFOL⟩

end Silmaril.Logic.Isabelle.Logics.FOL
