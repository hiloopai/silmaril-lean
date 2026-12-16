module

import Silmaril.SSA.IndexedKrishnaswami.SSA
import Silmaril.SSA.IndexedKrishnaswami.Thms

/-! # Small checked examples of the indexed SSA presentations -/

namespace SSA.Indexed

variable {S : Sig} {Γ J : Ctx S} (a b : S.Ty)

private abbrev fields : Fin 3 → S.Ty := Fin.cases a (two b a)

example : bindings (fields a b) = [a, .prod b a, b, a] := rfl

example : field (Γ := Γ) (fields a b) 0 = .s (.s (.s .z)) := rfl
example : field (Γ := Γ) (fields a b) 1 = .s .z := rfl
example : field (Γ := Γ) (fields a b) 2 = .z := rfl

/-- Identically typed endpoints are distinct tags. -/
example (v : SSA.Ord.Val S Γ a) : Ord.inj (fields a b) 0 v ≠ Ord.inj (fields a b) 2 v := by
  intro h
  cases h

example (v : Expr .unaryBinary S .imp Γ a) (r : Region .unaryBinary S (a :: Γ) J) :
    (Region.cases .unary (fun _ => a) v (fun _ => r)).expand = .let_ v.expand r.expand := rfl

example (v : Atom .mixed S Γ a) (k : ∀ i, Exit .mixed S (fields a b i :: Γ) J) :
    Rgn.Eqv
      (Exit.cases (.indexed (.inr rfl)) (fields a b)
        (.tag (.indexed (.inr rfl)) (fields a b) 2 v) k).expand.rgn
      ((k 2).expand.rgn.subst₁ v.expand.tm) :=
  Ord.cases_inj (fields a b) 2 v.expand (fun i => (k i).expand)

end SSA.Indexed
