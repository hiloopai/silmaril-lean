module

public import Silmaril.Logic.Isabelle.Logics.FOL.Defs
public import Mathlib.Logic.Equiv.List

/-! # Structural codes for first-order judgments -/

@[expose] public section

namespace Silmaril.Logic.Isabelle.Logics.FOL

/-- An application records its arity, symbol, and ordered argument codes. -/
def termCode {k} : Term k → ℕ
  | .var i => Nat.pair 0 i
  | .app (n := n) o ts =>
    Nat.pair (n + 1) (Nat.pair o (Encodable.encode (List.ofFn fun i => termCode (ts i))))

/-- Constructor tags distinguish primitive connectives even when classically equivalent. -/
def Formula.code : {k : ℕ} → Formula k → ℕ
  | _, .eq a b => Nat.pair 0 (Nat.pair (termCode a) (termCode b))
  | _, .rel r ts => Nat.pair 1 (termCode (.app r ts))
  | _, .bot => Nat.pair 2 0
  | _, .conj P Q => Nat.pair 3 (Nat.pair P.code Q.code)
  | _, .disj P Q => Nat.pair 4 (Nat.pair P.code Q.code)
  | _, .imp P Q => Nat.pair 5 (Nat.pair P.code Q.code)
  | _, .all P => Nat.pair 6 P.code
  | _, .ex P => Nat.pair 7 P.code

/-- Scope and the ordered list of local assumptions are part of the judgment. -/
def Seq.code (j : Seq) : ℕ :=
  Nat.pair j.k (Nat.pair (Encodable.encode (j.ctx.map Formula.code)) j.goal.code)

end Silmaril.Logic.Isabelle.Logics.FOL
