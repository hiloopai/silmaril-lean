module

public import Silmaril.SSA.Krishnaswami.Cat.FreydEquiv.Thms
public import Silmaril.SSA.Krishnaswami.Complete.Complete.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Complete.Freyd

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Complete/Freyd.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Completeness for Freyd categories with Elgot iteration

`SSA/Complete/Complete.lean` proves λ_iter and λ_lab complete for indexed Elgot Freyd categories.
By `SSA/Cat/FreydEquiv.lean` these are the same as Freyd categories with distributive coproducts
and Elgot iteration (`ElgotFreyd`), so the two calculi are complete for that class of models too:
every indexed Elgot Freyd category `K` is `K.toElgotFreyd.toIndexed`.

Soundness for an Elgot Freyd category `F` is soundness for `F.toIndexed`, so the statements below
are equivalences.
-/

@[expose] public section

universe u

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

variable {S : Sig}

/-- Soundness and completeness of λ_iter for Freyd categories with distributive coproducts and
Elgot iteration: provable equality is equality of denotations in all of them (in universe 0),
under all interpretations. -/
theorem Eqv.iff_interp_elgotFreyd {Γ : Ctx S} {A : S.Ty} {a a' : Tm S .imp Γ A} :
    a ≈ a' ↔ ∀ (V : Type) [Category.{0} V] [CartesianMonoidalCategory V] [Distributive V]
      (F : ElgotFreyd.{0} V) (I : Interp S F.toIndexed), I.interp a = I.interp a' :=
  Eqv.proof_iff_interp_elgotFreyd

/-- Soundness and completeness of λ_lab for Freyd categories with distributive coproducts and
Elgot iteration. -/
theorem LEqv.iff_interp_elgotFreyd {Γ : Ctx S} {L : S.LTy} {P : S.CTy} {u u' : LTm S Γ L P} :
    LEqv u u' ↔ ∀ (V : Type) [Category.{0} V] [CartesianMonoidalCategory V] [Distributive V]
      (F : ElgotFreyd.{0} V) (I : Interp S F.toIndexed), I.interpL u = I.interpL u' :=
  LEqv.proof_iff_interp_elgotFreyd

end SSA
