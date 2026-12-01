module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.Surface.Defs

/-! # Computed key tables for adaptive Boolean programs

A query key is an operator with a symbolic argument at its source type.
`AProg.keyList` collects the grounded keys along every path reachable under a
literal history. `keyTable P Q` is the duplicate-free list of keys reachable
in two programs. Deduplication uses classical decidable equality, so the
table exists but is not computed by evaluation.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {n : Nat}

/-- A typed query key: an operator and a symbolic argument at its source. -/
abbrev QKey (Φ : Type) [HasTy Φ (Ty α)] (Δ : BoundCtx (Ty α) n) :=
  Σ f : Φ, Symbol Δ (instrSrc (τ := Ty α) f)

namespace AProg

variable {pe : ε} {Δ : BoundCtx (Ty α) n} {A : Ty α}

/-- The grounded keys reachable under a literal history. -/
def keyList : {h : Nat} → (Fin h → Bool) → AProg Φ pe Δ A h → List (QKey Φ Δ)
  | _, _, .leaf _ => []
  | _, σ, .query f _ _ arg c =>
    ⟨f, arg.ground σ⟩ :: (c.keyList (Fin.cons true σ) ++ c.keyList (Fin.cons false σ))
  | _, σ, .branch j l r => if σ j then l.keyList σ else r.keyList σ

end AProg

open Classical in
/-- The duplicate-free keys reachable in two programs from the empty history. -/
noncomputable def keyTable {pe : ε} {Δ : BoundCtx (Ty α) n} {A : Ty α}
    (P Q : AProg Φ pe Δ A 0) : List (QKey Φ Δ) :=
  (P.keyList Fin.elim0 ++ Q.keyList Fin.elim0).dedup

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool
