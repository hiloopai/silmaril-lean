module

public import Silmaril.Semantics.Pomset.Thms
public import Mathlib.Data.Fintype.EquivFin

/-!
# Proofs: flattening `;`-chains of singletons and lists into `ofList`

Composite pomsets built from `single`, `ofList` and `;` are isomorphic to the
`ofList` of their labels in order.
-/

@[expose] public section

namespace Silmaril.Proofs.Semantics.SparcTso.TestVariant

open Silmaril.Semantics Pomset

universe v

variable {L : Type v}

/-- `{l} ≅ [l]`. -/
def isoSingle (l : L) : Iso (single.{0} l) (ofList [l]) where
  toEquiv :=
    { toFun _ := ⟨0, by simp⟩
      invFun _ := PUnit.unit
      left_inv _ := rfl
      right_inv i := Fin.ext (by have := i.2; simp at this; simp [this]) }
  lt_iff a b := by
    constructor
    · intro h
      have h' : (0 : ℕ) < 0 := h
      exact absurd h' (lt_irrefl 0)
    · intro h; exact h.elim
  label_eq _ := rfl

/-- `P;Q ≅ la ++ lb` from `P ≅ la` and `Q ≅ lb`. -/
noncomputable def isoSeq {A B : Pomset.{0} L} {la lb : List L} (e : Iso A (ofList la))
    (f : Iso B (ofList lb)) : Iso (seq A B) (ofList (la ++ lb)) :=
  (seqCongr e f).trans ((seqOfFinite _ _ (inferInstanceAs (Finite (Fin _)))).trans
    (ofListAppend la lb).symm)

/-- Transport along an equation of label lists. -/
def isoCast {A : Pomset.{0} L} {la lb : List L} (h : la = lb) (e : Iso A (ofList la)) :
    Iso A (ofList lb) := h ▸ e

end Silmaril.Proofs.Semantics.SparcTso.TestVariant
