module

public import Silmaril.SSA.CalculiTranslations.Reindexing.Defs
import Silmaril.Proofs.SSA.CalculiTranslations.Reindexing.Translations

/-!
# Neel Krishnaswami's Theorems A and B under (F5)

New generalization of the public signatures in `Trans.Denot`.
Ordinary indexed sequencing, sums and reindexing of the iterator
suffice. No fixed-point, exit, codiagonal or uniformity equation
is required of the computation iterator.
-/

public section

namespace SSA.CalculiTranslations.Reindexing

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

universe u v w w'

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
  {S : Sig} {J : IndexedElgotFreyd.{w'} V} {I : Interp S J} {K : IndexedFreyd.{w} V}
  {Γ Δ : Ctx S} {ε : Eff} {A : S.Ty} {L : S.LTy} {P : S.CTy}

/-- The uniformity square of §1.6, before assuming any iterator. -/
theorem carry_square (H : Freyd.{w} V) {G G' X Y : V} (u : G' ⟶ G) (g : H.Hom (G ⊗ X) (Y ⊕ₒ X)) :
    H.comp (carry H (H.reidx (u ▷ X) g))
      (H.J (Distributive.desc (Distributive.inl Y (G ⊗ X)) (u ▷ X ≫ Distributive.inr Y (G ⊗ X)))) =
      H.comp (H.J (u ▷ X)) (carry H g) :=
  Proofs.carry_square H u g

/-- Uniformity of an ordinary operator implies (F5) when carrying the
parameter. The computation category and the operator need no Elgot laws
besides this implication for pure changes of state. -/
@[expose] def ofUniform (H : Freyd.{w} V)
    (op : ∀ f, H.Hom (I.ty (S.esrc f)) (I.ty (S.etrg f)))
    (dagger : ∀ {X Y}, H.Hom X (Y ⊕ₒ X) → H.Hom X Y)
    (uniform : ∀ {X X' Y} (f : H.Hom X (Y ⊕ₒ X)) (g : H.Hom X' (Y ⊕ₒ X')) (h : X ⟶ X'),
      H.comp f (H.J (Distributive.desc (Distributive.inl Y X') (h ≫ Distributive.inr Y X'))) =
        H.comp (H.J h) g → dagger f = H.comp (H.J h) (dagger g)) : Operations I H.toIndexed where
  op := op
  loop g := dagger (carry H g)
  pull_loop u g := uniform _ _ _ (carry_square H u g)

/-- With the original dagger the construction agrees literally. -/
theorem ofUniform_original (H : ElgotFreyd.{w} V) (i : Interp S H.toIndexed) :
    ofUniform (I := i) H.toFreyd i.eop H.dagger H.uniformity = original i := rfl

namespace Operations

variable (F : Operations I K)

theorem direct_up (v : Tm S .pure Γ A) :
    F.direct (v.up (ε := ε)) = K.pure (I.interpP v) :=
  Proofs.direct_up F v

theorem direct_ren (ρ : Ren Γ Δ) (a : Tm S ε Γ A) :
    F.direct (a.ren ρ) = K.reidx (I.ren ρ) (F.direct a) :=
  Proofs.direct_ren F ρ a

theorem direct_subst (σ : Subst Γ Δ) (a : Tm S ε Γ A) :
    F.direct (a.subst σ) = K.reidx (I.subst σ) (F.direct a) :=
  Proofs.direct_subst F σ a

/-- Theorem A for both regions and labels. -/
theorem direct_D (t : LTm S Γ L P) : F.direct t.D = F.control t :=
  Proofs.direct_D F t

theorem control_ren (ρ : Ren Γ Δ) (t : LTm S Γ L P) :
    F.control (t.ren ρ) = K.reidx (I.ren (P.extRen ρ)) (F.control t) :=
  Proofs.control_ren F ρ t

theorem control_subst (σ : Subst Γ Δ) (t : LTm S Γ L P) :
    F.control (t.subst σ) = K.reidx (I.subst (P.extSubst σ)) (F.control t) :=
  Proofs.control_subst F σ t

/-- Lemma E includes empty label records. -/
theorem dispatch (M : S.LTy) (v : Tm S .pure Γ M.erase) (t : Lbl S Γ L M) :
    F.control (LTm.dispatch M v t) = K.reidx (lift (𝟙 _) (I.interpP v)) (F.control t) :=
  Proofs.dispatch F M v t

theorem control_Cren (a : Tm S ε Γ A) (ρ : Ren Γ Δ) (r : Reg S (A :: Δ) L) :
    F.control (a.Cren ρ r) = K.bind (K.reidx (I.ren ρ) (F.direct a)) (F.control r) :=
  Proofs.control_Cren F a ρ r

/-- Theorem B for an arbitrary continuation. -/
theorem control_C (a : Tm S ε Γ A) (r : Reg S (A :: Γ) L) :
    F.control (a.C r) = K.bind (F.direct a) (F.control r) := by
  simp [Tm.C, control_Cren]

theorem control_C_dispatch (L : S.LTy) (a : Tm S ε Γ L.erase) :
    F.control (a.C (LTm.dispatch L (.var .z) .stoup)) = F.direct a := by
  simp [control_C, dispatch, control, Interp.interpP]

theorem direct_D_C (L : S.LTy) (a : Tm S ε Γ L.erase) :
    F.direct (a.C (LTm.dispatch L (.var .z) .stoup)).D = F.direct a := by
  rw [direct_D, control_C_dispatch]

theorem control_C_D (r : Reg S Γ L) :
    F.control (r.D.C (LTm.dispatch L (.var .z) .stoup)) = F.control r := by
  rw [control_C_dispatch, direct_D]

end Operations

/-- Recover the source interpretation for the original primitives and iterator. -/
@[simp] theorem direct_original (I : Interp S J) (a : Tm S ε Γ A) :
    (original I).direct a = I.interp a :=
  Proofs.direct_original a

/-- `ofExt` is the identity at both shapes of the control judgment. -/
@[simp] theorem control_original (I : Interp S J) (t : LTm S Γ L P) :
    I.ofExt P ((original I).control t) = I.interpL t := by
  rw [← Operations.direct_D, direct_original, I.interp_D]

end SSA.CalculiTranslations.Reindexing
