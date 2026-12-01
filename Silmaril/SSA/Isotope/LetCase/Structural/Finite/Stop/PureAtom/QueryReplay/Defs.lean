module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.MultiQuery.Defs

/-! # Replaying one list of fixed queries into another

- `querySubst q` replaces each answer slot of `answerCtx Δ q` by its query
  term, and keeps the original slots. Binding pure queries replays natively
  to this substitution.
- `answerSlot n i` is the slot of answer `i` in an answer context over `n`
  original slots.
- `selectSlots K σ` maps the answer context of a list `q` into that of a list
  `K`. It sends answer `i` to answer `σ i` and keeps the original slots. When
  `K (σ i) = q i` this is a typed renaming. Answers of `K` outside the image
  of `σ` are unused, and two answers of `q` may share one slot of `K`.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom

open LocallyNameless (Tm)

variable {α Φ : Type} [HasTy Φ (Ty α)] {n : Nat} {Δ : BoundCtx (Ty α) n}

/-- Replace every answer slot by its query term. -/
def querySubst : {k : Nat} → (q : Fin k → Query Φ Δ) → Fin (n + k) → Tm Empty Φ n
  | 0, _ => Tm.bv
  | k + 1, q => Fin.cases (.op (q (Fin.last k)).op ((q (Fin.last k)).arg.term))
      (querySubst (fun i : Fin k => q i.castSucc))

/-- The slot of answer `i`. -/
def answerSlot (n : Nat) : {k : Nat} → Fin k → Fin (n + k)
  | _ + 1, i => Fin.lastCases 0 (fun j => (answerSlot n j).succ) i

/-- Send answer `i` of one list to answer `σ i` of `K`, keeping the original
slots. -/
def selectSlots {m : Nat} (K : Fin m → Query Φ Δ) : {k : Nat} → (Fin k → Fin m) → Fin (n + k) → Fin (n + m)
  | 0, _ => (answerWeaken Δ K).toFun
  | k + 1, σ => Fin.cases (answerSlot n (σ (Fin.last k)))
      (selectSlots K (fun i : Fin k => σ i.castSucc))

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom
