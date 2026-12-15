module

public import Silmaril.SSA.Krishnaswami.Lab.Strengthen.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Lab.Strengthen

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Lab/Strengthen.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA

variable {S : Sig}

namespace PRen

variable {Γ Δ : Ctx S} {A : S.Ty}

theorem Inv.lift {ρ : Ren Γ Δ} {ρ' : PRen Δ Γ} (h : Inv ρ ρ') :
    Inv (ρ.lift (A := A)) ρ'.lift :=
  Inv.proof_lift h

theorem inv_wk : Inv (Ren.wk (Γ := Γ) (A := A)) str := fun _ _ => rfl

theorem Sec.lift {ρ' : PRen Δ Γ} {ρ : Ren Γ Δ} (h : Sec ρ' ρ) :
    Sec (ρ'.lift (A := A)) ρ.lift :=
  Sec.proof_lift h

theorem sec_str : Sec (str (Γ := Γ) (A := A)) Ren.wk :=
  proof_sec_str

end PRen

/-- A partial renaming that undoes a renaming gives the term back. -/
theorem Tm.pren_ren {ε : Eff} {Γ Δ : Ctx S} {A : S.Ty} (a : Tm S ε Γ A) (ρ : Ren Γ Δ)
    (ρ' : PRen Δ Γ) (h : PRen.Inv ρ ρ') : (a.ren ρ).pren ρ' = some a :=
  Tm.proof_pren_ren a ρ ρ' h

/-- Where a partial renaming is defined on a term, the term is the renaming of the result. -/
theorem Tm.ren_of_pren {ε : Eff} {Γ Δ : Ctx S} {A : S.Ty} (a : Tm S ε Γ A) (ρ' : PRen Γ Δ)
    (ρ : Ren Δ Γ) (h : PRen.Sec ρ' ρ) (a' : Tm S ε Δ A) (ha : a.pren ρ' = some a') :
    a'.ren ρ = a :=
  Tm.proof_ren_of_pren a ρ' ρ h a' ha

namespace LTm

/-- A partial renaming that undoes a renaming gives the term back. -/
theorem pren_ren {Γ Δ : Ctx S} {L : S.LTy} {P : S.CTy} (t : LTm S Γ L P) (ρ : Ren Γ Δ)
    (ρ' : PRen Δ Γ) (h : PRen.Inv ρ ρ') : (t.ren ρ).pren ρ' = some t :=
  proof_pren_ren t ρ ρ' h

/-- Where a partial renaming is defined on a term, the term is the renaming of the result. -/
theorem ren_of_pren {Γ Δ : Ctx S} {L : S.LTy} {P : S.CTy} (t : LTm S Γ L P) (ρ' : PRen Γ Δ)
    (ρ : Ren Δ Γ) (h : PRen.Sec ρ' ρ) (t' : LTm S Δ L P) (ht : t.pren ρ' = some t') :
    t'.ren ρ = t :=
  proof_ren_of_pren t ρ' ρ h t' ht

/-- A weakened term is strengthened to the term. -/
theorem pren_str_wk {Γ : Ctx S} {L : S.LTy} {P : S.CTy} {A : S.Ty} (t : LTm S Γ L P) :
    (t.wk (B := A)).pren PRen.str = some t :=
  pren_ren t Ren.wk PRen.str PRen.inv_wk

/-- A term that is strengthened is the weakening of the result: its newest variable does not
occur in it. -/
theorem wk_of_pren_str {Γ : Ctx S} {L : S.LTy} {P : S.CTy} {A : S.Ty} {t : LTm S (A :: Γ) L P}
    {t' : LTm S Γ L P} (h : t.pren PRen.str = some t') : t'.wk = t :=
  ren_of_pren t PRen.str Ren.wk PRen.sec_str t' h

/-- Strengthening is defined exactly at the weakened terms. -/
theorem pren_str_eq_some_iff {Γ : Ctx S} {L : S.LTy} {P : S.CTy} {A : S.Ty}
    {t : LTm S (A :: Γ) L P} {t' : LTm S Γ L P} : t.pren PRen.str = some t' ↔ t'.wk = t :=
  ⟨wk_of_pren_str, fun h => h ▸ pren_str_wk t'⟩

end LTm

end SSA
