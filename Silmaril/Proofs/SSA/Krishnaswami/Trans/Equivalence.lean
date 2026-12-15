module

public import Silmaril.SSA.Krishnaswami.Trans.Equivalence.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Trans/Equivalence.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe w v u

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

variable {S : Sig}

theorem Eqv.proof_iff_C {Γ : Ctx S} {A : S.Ty} {a a' : Tm S .imp Γ A} :
    Eqv a a' ↔
      LEqv (a.C (.app (.stoup (L := .arr A)) (.var .z))) (a'.C (.app .stoup (.var .z))) := by
  constructor
  · intro h
    exact Tm.C_eqv h _
  · intro h
    exact ((Eqv.D_C_app a).symm.trans (Eqv.of_LEqv_reg h)).trans (Eqv.D_C_app a')

theorem LEqv.proof_iff_D_reg {Γ : Ctx S} {L : S.LTy} {r r' : Reg S Γ L} :
    LEqv r r' ↔ Eqv (LTm.D r) (LTm.D r') := by
  constructor
  · exact Eqv.of_LEqv_reg
  · intro h
    exact ((RoundTrip.C_D_dispatch r).symm.trans (Tm.C_eqv h _)).trans (RoundTrip.C_D_dispatch r')

theorem LEqv.proof_iff_D_lbl {Γ : Ctx S} {L M : S.LTy} {t t' : Lbl S Γ L M} :
    LEqv t t' ↔ Eqv (LTm.D t) (LTm.D t') := by
  constructor
  · exact Eqv.of_LEqv_lbl
  · intro h
    have e : LEqv (LTm.dispatch M (.var .z) t.wk) (LTm.dispatch M (.var .z) t'.wk) :=
      ((RoundTrip.C_D_dispatch_lab t).symm.trans (Tm.C_eqv h _)).trans
        (RoundTrip.C_D_dispatch_lab t')
    exact ((LEqv.tab_dispatch M t).symm.trans (LEqv.tab_congr M e)).trans (LEqv.tab_dispatch M t')

theorem LEqv.proof_iff_D {Γ : Ctx S} {L : S.LTy} : {P : S.CTy} → {u u' : LTm S Γ L P} →
    (LEqv u u' ↔ Eqv u.D u'.D)
  | .lab _, _, _ => LEqv.proof_iff_D_lbl
  | .reg, _, _ => LEqv.proof_iff_D_reg

section Complete

variable {ι : Sort*} {V : ι → Type u} [∀ i, Category.{v} (V i)]
  [∀ i, CartesianMonoidalCategory (V i)] [∀ i, Distributive (V i)]
  (K : ∀ i, IndexedElgotFreyd.{w} (V i)) (I : ∀ i, Interp S (K i))

theorem proof_complete_iff : IterComplete K I ↔ LabComplete K I := by
  constructor
  · intro hc Γ L P u u' h
    refine LEqv.proof_iff_D.mpr (hc _ _ fun i => ?_)
    cases P with
    | lab M => rw [(I i).interp_D_lbl, (I i).interp_D_lbl]; exact h i
    | reg => rw [(I i).interp_D_reg, (I i).interp_D_reg]; exact h i
  · intro hc Γ A a a' h
    refine Eqv.proof_iff_C.mpr (hc _ _ fun i => ?_)
    rw [(I i).interpL_C, (I i).interpL_C, h i]

end Complete

end SSA
