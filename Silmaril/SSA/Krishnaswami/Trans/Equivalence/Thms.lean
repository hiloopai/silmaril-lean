module

public import Silmaril.SSA.Krishnaswami.Trans.Equivalence.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Trans.Equivalence

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Trans/Equivalence.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe w v u

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

variable {S : Sig}

/-- proofs.md 9.1(a): `C` reflects as well as preserves the equations of λ_iter. -/
theorem Eqv.iff_C {Γ : Ctx S} {A : S.Ty} {a a' : Tm S .imp Γ A} :
    Eqv a a' ↔
      LEqv (a.C (.app (.stoup (L := .arr A)) (.var .z))) (a'.C (.app .stoup (.var .z))) :=
  Eqv.proof_iff_C

/-- proofs.md 9.1(b): `D` reflects as well as preserves the equations between regions. -/
theorem LEqv.iff_D_reg {Γ : Ctx S} {L : S.LTy} {r r' : Reg S Γ L} :
    LEqv r r' ↔ Eqv (LTm.D r) (LTm.D r') :=
  LEqv.proof_iff_D_reg

/-- proofs.md 9.1(c): `D` reflects as well as preserves the equations between label terms. -/
theorem LEqv.iff_D_lbl {Γ : Ctx S} {L M : S.LTy} {t t' : Lbl S Γ L M} :
    LEqv t t' ↔ Eqv (LTm.D t) (LTm.D t') :=
  LEqv.proof_iff_D_lbl

/-- proofs.md 9.1(b) and (c) together. -/
theorem LEqv.iff_D {Γ : Ctx S} {L : S.LTy} : {P : S.CTy} → {u u' : LTm S Γ L P} →
    (LEqv u u' ↔ Eqv u.D u'.D) :=
  @LEqv.proof_iff_D S Γ L

section Complete

variable {ι : Sort*} {V : ι → Type u} [∀ i, Category.{v} (V i)]
  [∀ i, CartesianMonoidalCategory (V i)] [∀ i, Distributive (V i)]
  (K : ∀ i, IndexedElgotFreyd.{w} (V i)) (I : ∀ i, Interp S (K i))

/-- proofs.md 9.2: λ_iter is complete for a family of models if and only if λ_lab is. -/
theorem complete_iff : IterComplete K I ↔ LabComplete K I :=
  proof_complete_iff K I

end Complete

end SSA
