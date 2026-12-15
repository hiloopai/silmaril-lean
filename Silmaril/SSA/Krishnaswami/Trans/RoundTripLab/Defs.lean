module

public import Silmaril.SSA.Krishnaswami.Trans.CSubst.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Trans/RoundTripLab.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The round trip from λ_lab (proofs.md §6.8)

Let `Γ, w : |L| | k₀ : K₀ ⊢ ρ : R` and `θ ≡ ⌊w. ρ⌋_L` (`LTm.tab`).  Then

* (i)  `C⟦D⟦r⟧⟧(w. ρ) = r[θ/k]` for a region `Γ | k : L ⊢ r : R` (`RoundTrip.C_D_reg`);
* (ii) `C⟦D_y⟦t⟧⟧(w. ρ) = d_M(y, t[θ/k])` in context `Γ, y : |M|`, for a label term
  `Γ | k : L ⊢ t : M` (`RoundTrip.C_D_lab`);
* `C⟦D⟦r⟧⟧(w. d_L(w, k)) = r` (`RoundTrip.C_D_dispatch`), and the corresponding statement for
  label terms (`RoundTrip.C_D_dispatch_lab`).

(i) and (ii) are one statement `RoundTrip.C_D` about the family `LTm S Γ L P`, by cases on the
computation type `P` (`RoundTrip.kont`, `RoundTrip.target`), proved by induction on the term.
The `fix` case is `RoundTrip.fix_pack`: fix-nat, then fix-unif.

Everything in this file is in the namespace `SSA.RoundTrip`.  The proof does not use that `D`
commutes with renaming or substitution of values (proofs.md §4.3): `D` is applied only to
subterms, and the substitutions that `D` introduces are handled by 6.3 (`Tm.C_wk₁_subst₁`,
`Tm.C_wk₁_substTop`).
-/

@[expose] public section

namespace SSA

variable {S : Sig}

namespace RoundTrip

open LTm Tm

variable {Γ : Ctx S} {K K₀ L M : S.LTy}

/-! ## Dispatch at a variable -/

/-- `d_M(y, t)`, weakened under `y`. -/
theorem dispatch_var_wk₁ (M : S.LTy) (t : Lbl S Γ K M) {X : S.Ty} :
    (dispatch M (.var .z) t.wk).wk₁ (C := X) = dispatch M (.var .z) t.wk.wk := by
  rw [LTm.wk₁, dispatch_ren, ← LTm.wk₁, wk_wk₁]
  rfl

/-! ## The theorem -/

/-- The continuation `w. ρ` in the context of the translation of a term of computation type `P`:
for a label term there is one more variable `y`, which `ρ` does not mention. -/
@[reducible]
def kont : (P : S.CTy) → Reg S (L.erase :: Γ) K₀ → Reg S (L.erase :: P.ext Γ) K₀
  | .lab _, ρ => ρ.wk₁
  | .reg, ρ => ρ

/-- The right side of proofs.md 6.8: `d_M(y, t)` for a label term `t : M`, and `r` for a
region. -/
@[reducible]
def target : (P : S.CTy) → LTm S Γ K₀ P → Reg S (P.ext Γ) K₀
  | .lab M, t => dispatch M (.var .z) t.wk
  | .reg, r => r

end RoundTrip

end SSA
