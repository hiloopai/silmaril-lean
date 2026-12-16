module

public import Silmaril.SSA.Krishnaswami9BA.RA.Typed.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Typed.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ : Ctx S} {ξ : Comp Γ} {Mem : Type} [NomSepAlg 𝔸 Mem]
  (R : RAV.Over I.Mt Mem)

section Sem

variable {l k : S.LTy} {L : LTyRD16 T.parts Γ l}

private theorem hAB_part {γ : I.env Γ} {D : Finset 𝔸} {c : T.Tr (I.lab l)} (V : RA.View 𝔸)
    (q : LPart 𝔸 Mem T.Fml) (hc : R.Cur V q.1.1) (hV : supp (𝔸 := 𝔸) V ⊆ D)
    (hq : supp (𝔸 := 𝔸) q.1 ⊆ D) :
    RSafeAt R L γ D V c q ↔ SafeAtD16 L γ D c (eraseL R q) :=
  rSafeAt_iff R hc hV ((RAV.supp_fst_subset q.1).trans hq)

private theorem hAB_tot {γ : I.env Γ} {D : Finset 𝔸} {c : T.Tr (I.lab l)} (V : RA.View 𝔸)
    (q : LPart 𝔸 Mem T.Fml) (hc : R.Cur V q.1.1) (hV : supp (𝔸 := 𝔸) V ⊆ D)
    (hq : supp (𝔸 := 𝔸) q.1 ⊆ D) :
    (∀ (m : WithTop ℕ) (O : Finset ℕ), q.2.Allows m O → RSafeAtT R L γ D V c q m O) ↔
      ∀ (m : WithTop ℕ) (O : Finset ℕ), (eraseL R q).2.Allows m O →
        SafeAtTD16 L γ D c (eraseL R q) m O :=
  forall_congr' fun _ => forall_congr' fun _ => imp_congr Iff.rfl
    (rSafeAtT_iff R hc hV ((RAV.supp_fst_subset q.1).trans hq))

theorem proof_rValidReg_iff9BA {r : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ} :
    RValidReg R L (fun γ => r.den γ) (fun γ => P.sat γ) ↔ CValidReg9BA L r P :=
  rValidReg_iff_sem R

theorem proof_rValidLab_iff9BA {t : CTm9BA T Γ ξ l (.lab k)} {M : LTyRD16 T.parts Γ k} :
    RValidLab R L (fun γ e => t.den γ e) (fun γ e => M.at γ e) ↔ CValidLab9BA L t M :=
  rValidLab_iff_sem R

theorem proof_rValidRegT_iff9BA {r : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ} :
    RValidRegT R L (fun γ => r.den γ) (fun γ => P.sat γ) ↔ CValidRegT9BA L r P :=
  rValidRegT_iff_sem R

theorem proof_rValidLabT_iff9BA {t : CTm9BA T Γ ξ l (.lab k)} {M : LTyRD16 T.parts Γ k} :
    RValidLabT R L (fun γ e => t.den γ e) (fun γ e => M.at γ e) ↔ CValidLabT9BA L t M :=
  rValidLabT_iff_sem R

end Sem

variable {𝓔 : CEffAlg9BA T}

theorem CJudg9BA.proof_rSafe_iff (j : CJudg9BA T 𝓔) : CJudg9BA.RSafe R j ↔ j.Safe := by
  cases j with
  | reg μ L r P ε =>
    cases μ with
    | part => exact proof_rValidReg_iff9BA R
    | tot => exact proof_rValidRegT_iff9BA R
  | lab μ L t M =>
    cases μ with
    | part => exact proof_rValidLab_iff9BA R
    | tot => exact proof_rValidLabT_iff9BA R
  | eqReg b L r r' P => exact and_congr (proof_rValidReg_iff9BA R) (proof_rValidReg_iff9BA R)
  | eqLab b L t t' M => exact and_congr (proof_rValidLab_iff9BA R) (proof_rValidLab_iff9BA R)

end Ref

end SSA
