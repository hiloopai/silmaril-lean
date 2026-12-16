module

import Silmaril.SSA.IndexedKrishnaswami.SSA
import Silmaril.SSA.IndexedKrishnaswami.Thms
import Mathlib.Algebra.BigOperators.Fin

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

/-- Strict η does not throw away the evaluation even with no arms. -/
example (v : Tm S .imp Γ .zero) (k : Tm S .imp (.zero :: Γ) b) :
    Eqv (.abort v) (.let_ v k) :=
  Iter.cases_eta Fin.elim0 v k

example (v : Atom .mixed S Γ (sum.fold (fields a b)))
    (k : Exit .mixed S (sum.fold (fields a b) :: Γ) J) :
    Rgn.Eqv (Exit.cases (.indexed (.inr rfl)) (fields a b) v
      (Exit.arm (.indexed (.inr rfl)) (fields a b) k)).expand.rgn (k.expand.rgn.subst₁ v.expand.tm) :=
  Exit.cases_eta _ _ v k

/-- Match arms rebind the stoup. The incoming term replaces only the input. -/
example {Ξ : SSA.EEC.Ctx S} {Δ : SSA.EEC.Stoup S} {Y : SSA.EEC.CTy S.Base}
    (P : Fin 3 → SSA.EEC.CTy S.Base) (t : Comp .mixed S Ξ Δ (EEC.oplus.fold P))
    (k : ∀ i, Comp .mixed S Ξ (some (P i)) Y) :
    (Comp.matchSum (.indexed (.inr rfl)) P .stoup k).ssubst t =
      Comp.matchSum (.indexed (.inr rfl)) P t k := rfl

/-- Change the two endpoint tags even though their types coincide. -/
example (v : Tm S .pure Γ a) :
    VEqv (Iter.flattenSum (fields a b) (singletonRows (Equiv.swap 0 2))
      (Iter.inj (fields a b ∘ Equiv.swap 0 2) 0 v)) (Iter.inj (fields a b) 2 v) :=
  Iter.flattenSum_inj (fields a b) (singletonRows (Equiv.swap 0 2)) 0 0 v

/-- A representation round trip in the expression bound by a region. -/
example {n m : Nat} (A : Fin n → S.Ty) (w : Fin m → Nat) (e : (Σ i, Fin (w i)) ≃ Fin n)
    (v : Tm S .imp Γ (product.fold A)) (r : Rgn S (product.fold A :: Γ) J) :
    Rgn.Eqv (.let_ (.let_ (.let_ v (Iter.nestProd A e (.var .z)).up)
      (Iter.flattenProd A e (.var .z)).up) r) (.let_ v r) :=
  Rgn.Eqv.let_congr_tm (Iter.flatten_nestProd_strict A e v) r

/-- Two alternatives, an empty row and a singleton. -/
private abbrev widths : Fin 3 → Nat := Fin.cases 2 (two 0 1)

example {Ξ : SSA.EEC.Ctx S} {Δ : SSA.EEC.Stoup S} (U : SSA.EEC.Side S)
    (B : Fin (∑ i, widths i) → SSA.EEC.CTy S.Base)
    (t : SSA.EEC.Cmp S Ξ Δ (EEC.oplus.fold (EEC.oplus.rows B (finSigmaFinEquiv (n := widths))))) :
    SSA.EEC.CEq U (EEC.nestChoice B (finSigmaFinEquiv (n := widths))
      (EEC.flattenChoice B (finSigmaFinEquiv (n := widths)) t)) t :=
  EEC.nest_flattenChoice U B _ t

end SSA.Indexed
