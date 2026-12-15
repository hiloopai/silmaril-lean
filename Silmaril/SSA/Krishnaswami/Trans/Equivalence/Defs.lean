module

public import Silmaril.SSA.Krishnaswami.Trans.CEqv.Thms
public import Silmaril.SSA.Krishnaswami.Trans.DEqv.Thms
public import Silmaril.SSA.Krishnaswami.Trans.RoundTripLab.Thms
public import Silmaril.SSA.Krishnaswami.Trans.Denot.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Trans/Equivalence.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The two theories are equivalent, and completeness transfers (proofs.md §9)

* `Eqv.iff_C` (9.1(a)): `a ≈ a'` if and only if `C⟦a⟧(x. k(x)) = C⟦a'⟧(x. k(x))`.
* `LEqv.iff_D_reg` (9.1(b)) and `LEqv.iff_D_lbl` (9.1(c)): two regions, or two label terms, are
  equal if and only if their translations by `D` are.  `LEqv.iff_D` is both at once.
* `complete_iff` (9.2): for a family of indexed Elgot Freyd categories with interpretations,
  λ_iter is complete for the family if and only if λ_lab is.

Each direction is one of the theorems of proofs.md §6: the translations preserve the equations
(6.5, 6.6), and the round trips hold up to provable equality (6.7, 6.8).
-/

@[expose] public section

universe w v u

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

variable {S : Sig}

/-! ## Completeness transfers -/

section Complete

variable {ι : Sort*} {V : ι → Type u} [∀ i, Category.{v} (V i)]
  [∀ i, CartesianMonoidalCategory (V i)] [∀ i, Distributive (V i)]
  (K : ∀ i, IndexedElgotFreyd.{w} (V i)) (I : ∀ i, Interp S (K i))

/-- λ_iter is complete for a family of indexed Elgot Freyd categories with interpretations: two
terms with the same denotation in every member are provably equal. -/
def IterComplete : Prop :=
  ∀ {Γ : Ctx S} {A : S.Ty} (a a' : Tm S .imp Γ A),
    (∀ i, (I i).interp a = (I i).interp a') → Eqv a a'

/-- λ_lab is complete for a family of indexed Elgot Freyd categories with interpretations. -/
def LabComplete : Prop :=
  ∀ {Γ : Ctx S} {L : S.LTy} {P : S.CTy} (u u' : LTm S Γ L P),
    (∀ i, (I i).interpL u = (I i).interpL u') → LEqv u u'

end Complete

end SSA
