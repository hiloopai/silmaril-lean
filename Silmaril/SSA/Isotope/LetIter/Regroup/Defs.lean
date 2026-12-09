module

public import Silmaril.Raw.SSA.Isotope.LetIter.LocallyNameless.Equiv

/-! # Two-phase loops and their phase-split form

For one-variable terms `p₁ : S ⊢ B + M` and `p₂ : M ⊢ B + S`:

- `body2 p₁ p₂ s`: a two-phase step on state `S`. Run phase 1 on `s`; exit
  on `inl`, or run phase 2 on the intermediate `m` and continue with its
  result.
- `body1 p₁ p₂ x`: the phase-split step on the phase state `S + M`. At
  `inl s` run phase 1 alone, continuing at `inr m`; at `inr m` run phase 2
  alone, continuing at `inl s'`.

`pl v p` reads the one-variable term `p` at `v`. The phases read only their
input; captured variables are not passed to them.
-/

@[expose] public section

namespace Silmaril.Isotope.LetIter.LocallyNameless.Regroup

variable {ν Φ : Type}

/-- A one-variable term read at `v`. -/
def pl {m : Nat} (v : Tm ν Φ m) (p : Tm ν Φ 1) : Tm ν Φ m := Tm.bsubst (fun _ => v) p

variable (p₁ p₂ : Tm ν Φ 1)

/-- Phase 1 in the split loop: exit, or continue to phase 2 (`inr`). -/
def C1 {m : Nat} (v : Tm ν Φ m) : Tm ν Φ m := .case (pl v p₁) (.inl (.bv 0)) (.inr (.inr (.bv 0)))
/-- Phase 2 in the split loop: exit, or continue to phase 1 (`inl`). -/
def Dt {m : Nat} (v : Tm ν Φ m) : Tm ν Φ m := .case (pl v p₂) (.inl (.bv 0)) (.inr (.inl (.bv 0)))
/-- The phase-split body on the phase state `S + M`: one phase per step. -/
def body1 {m : Nat} (v : Tm ν Φ m) : Tm ν Φ m := .case v (C1 p₁ (.bv 0)) (Dt p₂ (.bv 0))
/-- The two-phase body on `S`. -/
def body2 {m : Nat} (v : Tm ν Φ m) : Tm ν Φ m := .case (pl v p₁) (.inl (.bv 0)) (pl (.bv 0) p₂)

end Silmaril.Isotope.LetIter.LocallyNameless.Regroup
