module

public import Silmaril.SSA.Krishnaswami.Trans.Denot.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Trans.Denot

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Trans/Denot.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe w v u

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]

attribute [-simp] MonoidalCategory.comp_whiskerRight MonoidalCategory.whisker_assoc
  MonoidalCategory.tensor_whiskerLeft MonoidalCategory.whiskerRight_tensor

attribute [local simp] comp_lift_assoc comp_toUnit whisker_exchange whisker_exchange_assoc
  whiskerRight_comp_whiskerRight whiskerRight_comp_whiskerRight_assoc

namespace Interp

variable {S : Sig} {K : IndexedElgotFreyd.{w} V} (I : Interp S K)

/-! ## Lemma E -/

/-- Lemma E (5.1), for an arbitrary tag: `⟦d_L(v, t)⟧ = ⟨id, ⟦v⟧ₚ⟩*⟦t⟧`. -/
theorem interpL_dispatch {K₀ : S.LTy} {Γ : Ctx S} (L : S.LTy) (v : Tm S .pure Γ L.erase)
    (t : Lbl S Γ K₀ L) :
    I.interpL (LTm.dispatch L v t) = K.reidx (lift (𝟙 _) (I.interpP v)) (I.interpL t) :=
  proof_interpL_dispatch I L v t

/-- Lemma E (5.1): `⟦d_L(w, t)⟧ = ⟦t⟧`, for `w` the newest variable. -/
theorem interpL_dispatch_var {K₀ : S.LTy} {Γ : Ctx S} (L : S.LTy) (t : Lbl S Γ K₀ L) :
    I.interpL (LTm.dispatch L (.var .z) t.wk) = I.interpL t := by
  simp [interpL_dispatch, interpL_ren, lreidx, interpP]

/-- Theorem A (5.2): `⟦D u⟧ = ⟦u⟧`. -/
theorem interp_D {Γ : Ctx S} {L : S.LTy} {P : S.CTy} (u : LTm S Γ L P) :
    I.ofExt P (I.interp u.D) = I.interpL u :=
  proof_interp_D I u

/-- Theorem A for label terms: `⟦D_y⟦t⟧⟧ = ⟦t⟧`. -/
theorem interp_D_lbl {Γ : Ctx S} {L M : S.LTy} (t : Lbl S Γ L M) :
    I.interp t.D = I.interpL t :=
  I.interp_D t

/-- Theorem A for regions: `⟦D⟦r⟧⟧ = ⟦r⟧`. -/
theorem interp_D_reg {Γ : Ctx S} {L : S.LTy} (r : Reg S Γ L) :
    I.interp r.D = I.interpL r :=
  I.interp_D r

/-! ## Theorem B -/

/-- Theorem B (5.3), with the renaming: `⟦C⟦a[ρ]⟧(x. r)⟧ = ⟦ρ⟧*⟦a⟧ ▷ ⟦r⟧`. -/
theorem interpL_Cren {ε : Eff} {Γ Δ : Ctx S} {A : S.Ty} {L : S.LTy} (a : Tm S ε Γ A)
    (ρ : Ren Γ Δ) (r : Reg S (A :: Δ) L) :
    I.interpL (a.Cren ρ r) = K.bind (K.reidx (I.ren ρ) (I.interp a)) (I.interpL r) :=
  proof_interpL_Cren I a ρ r

/-- Theorem B (5.3): `⟦C⟦a⟧(x. r)⟧ = ⟦a⟧ ▷ ⟦r⟧`. -/
theorem interpL_C {ε : Eff} {Γ : Ctx S} {A : S.Ty} {L : S.LTy} (a : Tm S ε Γ A)
    (r : Reg S (A :: Γ) L) :
    I.interpL (a.C r) = K.bind (I.interp a) (I.interpL r) := by
  simp [Tm.C, interpL_Cren]

/-! ## Corollary 5.4 -/

/-- Corollary 5.4(a): `⟦C⟦a⟧(w. d_L(w, k))⟧ = ⟦a⟧`. -/
theorem interpL_C_dispatch {ε : Eff} {Γ : Ctx S} (L : S.LTy) (a : Tm S ε Γ L.erase) :
    I.interpL (a.C (LTm.dispatch L (.var .z) .stoup)) = I.interp a := by
  simp [interpL_C, interpL_dispatch, interpL, interpP]

/-- Corollary 5.4(b): `⟦D⟦C⟦a⟧(w. d_L(w, k))⟧⟧ = ⟦a⟧`. -/
theorem interp_D_C {ε : Eff} {Γ : Ctx S} (L : S.LTy) (a : Tm S ε Γ L.erase) :
    I.interp (a.C (LTm.dispatch L (.var .z) .stoup)).D = I.interp a := by
  rw [interp_D_reg, interpL_C_dispatch]

/-- Corollary 5.4(c): `⟦C⟦D⟦r⟧⟧(w. d_L(w, k))⟧ = ⟦r⟧`. -/
theorem interpL_C_D {Γ : Ctx S} {L : S.LTy} (r : Reg S Γ L) :
    I.interpL (r.D.C (LTm.dispatch L (.var .z) .stoup)) = I.interpL r := by
  rw [interpL_C_dispatch, interp_D_reg]

end Interp

end SSA
