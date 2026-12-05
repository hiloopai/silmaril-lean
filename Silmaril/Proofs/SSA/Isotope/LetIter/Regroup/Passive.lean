module

public import Silmaril.Proofs.SSA.Isotope.LetIter.Regroup
public import Silmaril.SSA.Isotope.LetIter.Regroup.Chain.Defs

/-! # Proofs: regrouping a two-phase summand inside a dispatcher -/

public section

namespace Silmaril.Isotope.LetIter.LocallyNameless.Regroup

open Silmaril (coprod)

variable {τ : Type} [TypeFormers τ] {ν Φ ε : Type} [DecidableEq ν] [HasTy Φ τ] [HasEff Φ ε] {pe : ε}
  {Γ : Isotope.Ctx ν τ}

local notation "Eq'" => Equiv pe Γ

section Templates

variable (r p q : Tm ν Φ 1)

def CgP {m : Nat} (v : Tm ν Φ m) : Tm ν Φ m := .case (bodyP r p q v) (.inl (.bv 0)) (.inr (.inl (.bv 0)))
def gP {m : Nat} (v : Tm ν Φ m) : Tm ν Φ m := .case v (CgP r p q (.bv 0)) (Qk q (.bv 0))
def FR {m : Nat} (v : Tm ν Φ m) : Tm ν Φ m := .case (pl v r) (.inl (.inl (.bv 0))) (.inl (.inr (.inl (.bv 0))))
def FP {m : Nat} (v : Tm ν Φ m) : Tm ν Φ m := .case (pl v p) (.inl (.inl (.bv 0))) (.inr (.inr (.bv 0)))
def FQ {m : Nat} (v : Tm ν Φ m) : Tm ν Φ m := .case (pl v q) (.inl (.inl (.bv 0))) (.inl (.inr (.inl (.bv 0))))
def FTP {m : Nat} (v : Tm ν Φ m) : Tm ν Φ m :=
  .case v (.case (.bv 0) (FR r (.bv 0)) (FP p (.bv 0))) (FQ q (.bv 0))

omit [DecidableEq ν]

@[simp] theorem rename_Rk {m k : Nat} (ρ : Fin m → Fin k) (v : Tm ν Φ m) :
    Tm.rename ρ (Rk r v) = Rk r (Tm.rename ρ v) := by simp [Rk, Tm.rename, Tm.up]
@[simp] theorem rename_Pk {m k : Nat} (ρ : Fin m → Fin k) (v : Tm ν Φ m) :
    Tm.rename ρ (Pk p v) = Pk p (Tm.rename ρ v) := by simp [Pk, Tm.rename, Tm.up]
@[simp] theorem rename_Qk {m k : Nat} (ρ : Fin m → Fin k) (v : Tm ν Φ m) :
    Tm.rename ρ (Qk q v) = Qk q (Tm.rename ρ v) := by simp [Qk, Tm.rename, Tm.up]
@[simp] theorem rename_bodyP {m k : Nat} (ρ : Fin m → Fin k) (v : Tm ν Φ m) :
    Tm.rename ρ (bodyP r p q v) = bodyP r p q (Tm.rename ρ v) := by simp [bodyP, Tm.rename, Tm.up]
@[simp] theorem rename_CgP {m k : Nat} (ρ : Fin m → Fin k) (v : Tm ν Φ m) :
    Tm.rename ρ (CgP r p q v) = CgP r p q (Tm.rename ρ v) := by simp [CgP, Tm.rename, Tm.up]
@[simp] theorem rename_gP {m k : Nat} (ρ : Fin m → Fin k) (v : Tm ν Φ m) :
    Tm.rename ρ (gP r p q v) = gP r p q (Tm.rename ρ v) := by simp [gP, Tm.rename, Tm.up]
@[simp] theorem rename_FTP {m k : Nat} (ρ : Fin m → Fin k) (v : Tm ν Φ m) :
    Tm.rename ρ (FTP r p q v) = FTP r p q (Tm.rename ρ v) := by
  simp [FTP, FR, FP, FQ, Tm.rename, Tm.up]
@[simp] theorem bsubst_CgP {m k : Nat} (σ : Fin m → Tm ν Φ k) (v : Tm ν Φ m) :
    Tm.bsubst σ (CgP r p q v) = CgP r p q (Tm.bsubst σ v) := by simp [CgP, bodyP, Tm.bsubst, Tm.upSub]
@[simp] theorem bsubst_Qk {m k : Nat} (σ : Fin m → Tm ν Φ k) (v : Tm ν Φ m) :
    Tm.bsubst σ (Qk q v) = Qk q (Tm.bsubst σ v) := by simp [Qk, Tm.bsubst, Tm.upSub]
@[simp] theorem bsubst_gP {m k : Nat} (σ : Fin m → Tm ν Φ k) (v : Tm ν Φ m) :
    Tm.bsubst σ (gP r p q v) = gP r p q (Tm.bsubst σ v) := by simp [gP, Tm.bsubst, Tm.upSub]
@[simp] theorem bsubst_FTP {m k : Nat} (σ : Fin m → Tm ν Φ k) (v : Tm ν Φ m) :
    Tm.bsubst σ (FTP r p q v) = FTP r p q (Tm.bsubst σ v) := by
  simp [FTP, FR, FP, FQ, Tm.bsubst, Tm.upSub]

theorem underBinder_FTP {n : Nat} :
    Tm.underBinder (FTP r p q (.bv (0 : Fin (n + 1)))) = FTP r p q (.bv 0) := by
  rw [underBinder_eq, rename_FTP]
  rfl

/-- The inner loop of the passive construction. -/
abbrev JP {n : Nat} : Tm ν Φ (n + 1) := .iter (.bv 0) (FTP r p q (.bv 0))

theorem underBinder_JP {n : Nat} : Tm.underBinder (JP r p q (n := n)) = JP r p q := by
  simp [underBinder_eq, Tm.rename, Tm.up]

end Templates

section Typing

variable {r p q : Tm ν Φ 1} {C A M B : τ}
  (hr : HasType Φ Γ ((BoundCtx.nil : BoundCtx τ 0).snoc C) r (coprod B (coprod C A)))
  (hp : HasType Φ Γ ((BoundCtx.nil : BoundCtx τ 0).snoc A) p (coprod B M))
  (hq : HasType Φ Γ ((BoundCtx.nil : BoundCtx τ 0).snoc M) q (coprod B (coprod C A)))

local notation "X" => coprod C A
local notation "Y" => coprod (coprod C A) M
local notation "O" => coprod B (coprod (coprod C A) M)
local notation "FO" => coprod (coprod B (coprod (coprod C A) M)) (coprod (coprod C A) M)

variable {m : Nat} {β : BoundCtx τ m}

include hr hp hq

omit hp hq in
theorem Rk_hasType {v : Tm ν Φ m} (hv : HasType Φ Γ β v C) : HasType Φ Γ β (Rk r v) O :=
  .case (pl_hasType hv hr) (.inl .bv) (.inr (.inl .bv))
omit hr hq in
theorem Pk_hasType {v : Tm ν Φ m} (hv : HasType Φ Γ β v A) : HasType Φ Γ β (Pk p v) O :=
  .case (pl_hasType hv hp) (.inl .bv) (.inr (.inr .bv))
omit hr hp in
theorem Qk_hasType {v : Tm ν Φ m} (hv : HasType Φ Γ β v M) : HasType Φ Γ β (Qk q v) O :=
  .case (pl_hasType hv hq) (.inl .bv) (.inr (.inl .bv))

theorem splitP_hasType {v : Tm ν Φ m} (hv : HasType Φ Γ β v Y) : HasType Φ Γ β (splitP r p q v) O :=
  .case hv (.case .bv (Rk_hasType hr .bv) (Pk_hasType hp .bv)) (Qk_hasType hq .bv)
theorem bodyP_hasType {v : Tm ν Φ m} (hv : HasType Φ Γ β v X) :
    HasType Φ Γ β (bodyP r p q v) (coprod B X) :=
  .case hv (pl_hasType .bv hr) (.case (pl_hasType .bv hp) (.inl .bv) (pl_hasType .bv hq))
theorem CgP_hasType {v : Tm ν Φ m} (hv : HasType Φ Γ β v X) : HasType Φ Γ β (CgP r p q v) O :=
  .case (bodyP_hasType hr hp hq hv) (.inl .bv) (.inr (.inl .bv))
theorem gP_hasType {v : Tm ν Φ m} (hv : HasType Φ Γ β v Y) : HasType Φ Γ β (gP r p q v) O :=
  .case hv (CgP_hasType hr hp hq .bv) (Qk_hasType hq .bv)
omit hp hq in
theorem FR_hasType {v : Tm ν Φ m} (hv : HasType Φ Γ β v C) : HasType Φ Γ β (FR r v) FO :=
  .case (pl_hasType hv hr) (.inl (.inl .bv)) (.inl (.inr (.inl .bv)))
omit hr hq in
theorem FP_hasType {v : Tm ν Φ m} (hv : HasType Φ Γ β v A) : HasType Φ Γ β (FP p v) FO :=
  .case (pl_hasType hv hp) (.inl (.inl .bv)) (.inr (.inr .bv))
omit hr hp in
theorem FQ_hasType {v : Tm ν Φ m} (hv : HasType Φ Γ β v M) : HasType Φ Γ β (FQ q v) FO :=
  .case (pl_hasType hv hq) (.inl (.inl .bv)) (.inl (.inr (.inl .bv)))
theorem FTP_hasType {v : Tm ν Φ m} (hv : HasType Φ Γ β v Y) : HasType Φ Γ β (FTP r p q v) FO :=
  .case hv (.case .bv (FR_hasType hr .bv) (FP_hasType hp .bv)) (FQ_hasType hq .bv)

theorem JP_hasType {n : Nat} {β : BoundCtx τ n} : HasType Φ Γ (β.snoc Y) (JP r p q) O :=
  .iter .bv (FTP_hasType hr hp hq .bv)

omit hr hp hq in
/-- A leaf that exits or continues the outer loop: the second case drops. -/
theorem leaf_out {e : Tm ν Φ m} {E : τ} {w R : Tm ν Φ (m + 1)} (he : HasType Φ Γ β e (coprod B E))
    (hpw : Pure pe w) (hw : HasType Φ Γ (β.snoc E) w O) (hR : HasType Φ Γ (β.snoc Y) R O) :
    Eq' β (.case (.case e (.inl (.inl (.bv 0))) (.inl w)) (.bv 0) R) (.case e (.inl (.bv 0)) w) O := by
  have hl : HasType Φ Γ (β.snoc B) (.inl (.inl (.bv 0))) FO := .inl (.inl .bv)
  have hrr : HasType Φ Γ (β.snoc E) (.inl w) FO := .inl hw
  have hL : HasType Φ Γ (β.snoc O) (.bv 0) O := .bv
  have e₁ := case_case (pe := pe) he hl hrr hL hR
  simp only [underBinder_bv] at e₁
  have hb : HasType Φ Γ (β.snoc B) (.inl (.bv 0)) O := .inl .bv
  have hL₁ : HasType Φ Γ ((β.snoc B).snoc O) (.bv 0) O := .bv
  have hL₂ : HasType Φ Γ ((β.snoc E).snoc O) (.bv 0) O := .bv
  exact e₁.trans (.case (.refl he) (case_inl (.inl .bv) hb hL₁ hR.underBinder) (case_inl hpw hw hL₂ hR.underBinder))

omit hr hp hq in
/-- A leaf that continues the inner loop. -/
theorem leaf_in {e : Tm ν Φ m} {E : τ} {w R : Tm ν Φ (m + 1)} (he : HasType Φ Γ β e (coprod B E))
    (hpw : Pure pe w) (hw : HasType Φ Γ (β.snoc E) w Y) (hR : HasType Φ Γ (β.snoc Y) R O) :
    Eq' β (.case (.case e (.inl (.inl (.bv 0))) (.inr w)) (.bv 0) R)
      (.case e (.inl (.bv 0)) (Tm.instantiate (Tm.underBinder R) w)) O := by
  have hl : HasType Φ Γ (β.snoc B) (.inl (.inl (.bv 0))) FO := .inl (.inl .bv)
  have hrr : HasType Φ Γ (β.snoc E) (.inr w) FO := .inr hw
  have hL : HasType Φ Γ (β.snoc O) (.bv 0) O := .bv
  have e₁ := case_case (pe := pe) he hl hrr hL hR
  simp only [underBinder_bv] at e₁
  have hb : HasType Φ Γ (β.snoc B) (.inl (.bv 0)) O := .inl .bv
  have hL₁ : HasType Φ Γ ((β.snoc B).snoc O) (.bv 0) O := .bv
  have hL₂ : HasType Φ Γ ((β.snoc E).snoc O) (.bv 0) O := .bv
  exact e₁.trans (.case (.refl he) (case_inl (.inl .bv) hb hL₁ hR.underBinder) (case_inr hpw hw hL₂ hR.underBinder))

/-- **Flattening.** -/
theorem flattenP :
    Eq' (β.snoc Y) (.case (FTP r p q (.bv 0)) (.bv 0) (.inr (.bv 0))) (splitP r p q (.bv 0)) O := by
  have hy : HasType Φ Γ (β.snoc Y) (.bv 0) Y := .bv
  have hx : HasType Φ Γ ((β.snoc Y).snoc X) (.bv 0) X := .bv
  have hl : HasType Φ Γ ((β.snoc Y).snoc X) (.case (.bv 0) (FR r (.bv 0)) (FP p (.bv 0))) FO :=
    .case hx (FR_hasType hr .bv) (FP_hasType hp .bv)
  have hL : HasType Φ Γ ((β.snoc Y).snoc O) (.bv 0) O := .bv
  have hR : HasType Φ Γ ((β.snoc Y).snoc Y) (.inr (.bv 0)) O := .inr .bv
  have e₁ := case_case (pe := pe) hy hl (FQ_hasType hq (.bv (ι := 0))) hL hR
  simp only [underBinder_bv, underBinder_inr_bv] at e₁
  refine e₁.trans (.case (.refl hy) ?_ ?_)
  · have hL' : HasType Φ Γ (((β.snoc Y).snoc X).snoc O) (.bv 0) O := .bv
    have hR' : HasType Φ Γ (((β.snoc Y).snoc X).snoc Y) (.inr (.bv 0)) O := .inr .bv
    have e₂ := case_case (pe := pe) hx (FR_hasType hr (.bv (ι := 0))) (FP_hasType hp (.bv (ι := 0))) hL' hR'
    simp only [underBinder_bv, underBinder_inr_bv] at e₂
    refine e₂.trans (.case (.refl hx) ?_ ?_)
    · have hc : HasType Φ Γ (((β.snoc Y).snoc X).snoc C) (.bv 0) C := .bv
      have hw : HasType Φ Γ ((((β.snoc Y).snoc X).snoc C).snoc X) (.inr (.inl (.bv 0))) O := .inr (.inl .bv)
      have hR'' : HasType Φ Γ ((((β.snoc Y).snoc X).snoc C).snoc Y) (.inr (.bv 0)) O := .inr .bv
      exact leaf_out (pl_hasType hc hr) (.inr (.inl .bv)) hw hR''
    · have ha : HasType Φ Γ (((β.snoc Y).snoc X).snoc A) (.bv 0) A := .bv
      have hw : HasType Φ Γ ((((β.snoc Y).snoc X).snoc A).snoc M) (.inr (.bv 0)) Y := .inr .bv
      have hR'' : HasType Φ Γ ((((β.snoc Y).snoc X).snoc A).snoc Y) (.inr (.bv 0)) O := .inr .bv
      exact leaf_in (pl_hasType ha hp) (.inr .bv) hw hR''
  · have hm : HasType Φ Γ ((β.snoc Y).snoc M) (.bv 0) M := .bv
    have hw : HasType Φ Γ (((β.snoc Y).snoc M).snoc X) (.inr (.inl (.bv 0))) O := .inr (.inl .bv)
    have hR'' : HasType Φ Γ (((β.snoc Y).snoc M).snoc Y) (.inr (.bv 0)) O := .inr .bv
    exact leaf_out (pl_hasType hm hq) (.inr (.inl .bv)) hw hR''

/-- From `M`, the inner loop is one `q` step. -/
theorem iter_inrP {v : Tm ν Φ m} (hpv : Pure pe v) (hv : HasType Φ Γ β v M) :
    Eq' β (.iter (.inr v) (FTP r p q (.bv 0))) (Qk q v) O := by
  have hiv : HasType Φ Γ β (.inr v) Y := .inr hv
  have e₁ := Equiv.fixpoint (pureEff := pe) hiv (FTP_hasType hr hp hq (.bv (ι := 0)))
  simp only [underBinder_FTP] at e₁
  have hbody : HasType Φ Γ (β.snoc Y) (.case (FTP r p q (.bv 0)) (.bv 0) (JP r p q)) O :=
    .case (FTP_hasType hr hp hq .bv) .bv (JP_hasType hr hp hq)
  have e₂ := Equiv.letBeta (pureEff := pe) (.inr hpv) hiv hbody
  have hinst : Tm.instantiate (.case (FTP r p q (.bv 0)) (.bv 0) (JP r p q)) (.inr v) =
      .case (FTP r p q (.inr v)) (.bv 0) (JP r p q) := by
    simp [Tm.instantiate, Tm.bsubst, Tm.upSub]
  rw [hinst] at e₂
  have hx₀ : HasType Φ Γ (β.snoc X) (.bv 0) X := .bv
  have hl : HasType Φ Γ (β.snoc X) (.case (.bv 0) (FR r (.bv 0)) (FP p (.bv 0))) FO :=
    .case hx₀ (FR_hasType hr .bv) (FP_hasType hp .bv)
  have e₃ := case_case (pe := pe) (L := .bv 0) (R := JP r p q) hiv hl (FQ_hasType hq (.bv (ι := 0))) .bv
    (JP_hasType hr hp hq)
  simp only [underBinder_bv, underBinder_JP] at e₃
  have hl₃ : HasType Φ Γ (β.snoc X) (.case (.case (.bv 0) (FR r (.bv 0)) (FP p (.bv 0))) (.bv 0) (JP r p q)) O :=
    .case hl .bv (JP_hasType hr hp hq)
  have hr₃ : HasType Φ Γ (β.snoc M) (.case (FQ q (.bv 0)) (.bv 0) (JP r p q)) O :=
    .case (FQ_hasType hq .bv) .bv (JP_hasType hr hp hq)
  have e₄ := case_inr (pe := pe) hpv hv hl₃ hr₃
  have hinst₄ : Tm.instantiate (.case (FQ q (.bv 0)) (.bv 0) (JP r p q)) v =
      .case (FQ q v) (.bv 0) (JP r p q) := by
    simp [Tm.instantiate, FQ, Tm.bsubst, Tm.upSub]
  rw [hinst₄] at e₄
  have hw : HasType Φ Γ (β.snoc X) (.inr (.inl (.bv 0))) O := .inr (.inl .bv)
  exact e₁.trans (e₂.trans (e₃.trans (e₄.trans
    (leaf_out (pl_hasType hv hq) (.inr (.inl .bv)) hw (JP_hasType hr hp hq)))))

/-- `CgP` reads the passive step or the first phase, then the second. -/
theorem CgP_eq {v : Tm ν Φ m} (hv : HasType Φ Γ β v X) :
    Eq' β (CgP r p q v) (.case v (Rk r (.bv 0)) (.case (pl (.bv 0) p) (.inl (.bv 0)) (Qk q (.bv 0)))) O := by
  have hl : HasType Φ Γ (β.snoc C) (pl (.bv 0) r) (coprod B X) := pl_hasType .bv hr
  have hrr : HasType Φ Γ (β.snoc A) (.case (pl (.bv 0) p) (.inl (.bv 0)) (pl (.bv 0) q)) (coprod B X) :=
    .case (pl_hasType .bv hp) (.inl .bv) (pl_hasType .bv hq)
  have hL : HasType Φ Γ (β.snoc B) (.inl (.bv 0)) O := .inl .bv
  have hR : HasType Φ Γ (β.snoc X) (.inr (.inl (.bv 0))) O := .inr (.inl .bv)
  have e := case_case (pe := pe) hv hl hrr hL hR
  simp only [underBinder_inl_bv, underBinder_inr_inl_bv] at e
  refine e.trans (.case (.refl hv) (.refl (Rk_hasType hr .bv)) ?_)
  have he : HasType Φ Γ (β.snoc A) (pl (.bv 0) p) (coprod B M) := pl_hasType .bv hp
  have hl' : HasType Φ Γ ((β.snoc A).snoc B) (.inl (.bv 0)) (coprod B X) := .inl .bv
  have hr' : HasType Φ Γ ((β.snoc A).snoc M) (pl (.bv 0) q) (coprod B X) := pl_hasType .bv hq
  have hL' : HasType Φ Γ ((β.snoc A).snoc B) (.inl (.bv 0)) O := .inl .bv
  have hR' : HasType Φ Γ ((β.snoc A).snoc X) (.inr (.inl (.bv 0))) O := .inr (.inl .bv)
  have e' := case_case (pe := pe) he hl' hr' hL' hR'
  simp only [underBinder_inl_bv, underBinder_inr_inl_bv] at e'
  have hb : HasType Φ Γ ((β.snoc A).snoc B) (.bv 0) B := .bv
  have hL'' : HasType Φ Γ (((β.snoc A).snoc B).snoc B) (.inl (.bv 0)) O := .inl .bv
  have hR'' : HasType Φ Γ (((β.snoc A).snoc B).snoc X) (.inr (.inl (.bv 0))) O := .inr (.inl .bv)
  have hm : HasType Φ Γ ((β.snoc A).snoc M) (.bv 0) M := .bv
  exact e'.trans (.case (.refl he) (case_inl .bv hb hL'' hR'') (.refl (Qk_hasType hq hm)))

/-- **The inner loop is `gP`.** -/
theorem inner_iterP : Eq' (β.snoc Y) (JP r p q) (gP r p q (.bv 0)) O := by
  have hy : HasType Φ Γ (β.snoc Y) (.bv 0) Y := .bv
  have e₁ := Equiv.fixpoint (pureEff := pe) hy (FTP_hasType hr hp hq (.bv (ι := 0)))
  simp only [underBinder_FTP] at e₁
  have hbody : HasType Φ Γ ((β.snoc Y).snoc Y) (.case (FTP r p q (.bv 0)) (.bv 0) (JP r p q)) O :=
    .case (FTP_hasType hr hp hq .bv) .bv (JP_hasType hr hp hq)
  have e₂ := Equiv.letBeta (pureEff := pe) .bv hy hbody
  have hinst : Tm.instantiate (.case (FTP r p q (.bv 0)) (.bv 0) (JP r p q)) (.bv 0) =
      (.case (FTP r p q (.bv 0)) (.bv 0) (JP r p q) : Tm ν Φ (m + 1)) := by
    simp [Tm.instantiate, Tm.bsubst, Tm.upSub]
  rw [hinst] at e₂
  have hx : HasType Φ Γ ((β.snoc Y).snoc X) (.bv 0) X := .bv
  have hl : HasType Φ Γ ((β.snoc Y).snoc X) (.case (.bv 0) (FR r (.bv 0)) (FP p (.bv 0))) FO :=
    .case hx (FR_hasType hr .bv) (FP_hasType hp .bv)
  have e₃ := case_case (pe := pe) (L := .bv 0) (R := JP r p q) hy hl (FQ_hasType hq (.bv (ι := 0))) .bv
    (JP_hasType hr hp hq)
  simp only [underBinder_bv, underBinder_JP] at e₃
  refine e₁.trans (e₂.trans (e₃.trans (.case (.refl hy) ?_ ?_)))
  · have e₄ := case_case (pe := pe) (L := .bv 0) (R := JP r p q) hx (FR_hasType hr (.bv (ι := 0)))
      (FP_hasType hp (.bv (ι := 0))) .bv (JP_hasType hr hp hq)
    simp only [underBinder_bv, underBinder_JP] at e₄
    refine e₄.trans ((Equiv.case (.refl hx) ?_ ?_).trans (CgP_eq hr hp hq hx).symm)
    · have hc : HasType Φ Γ (((β.snoc Y).snoc X).snoc C) (.bv 0) C := .bv
      have hw : HasType Φ Γ ((((β.snoc Y).snoc X).snoc C).snoc X) (.inr (.inl (.bv 0))) O := .inr (.inl .bv)
      exact leaf_out (pl_hasType hc hr) (.inr (.inl .bv)) hw (JP_hasType hr hp hq)
    · have ha : HasType Φ Γ (((β.snoc Y).snoc X).snoc A) (.bv 0) A := .bv
      have hw : HasType Φ Γ ((((β.snoc Y).snoc X).snoc A).snoc M) (.inr (.bv 0)) Y := .inr .bv
      have e₅ := leaf_in (pe := pe) (pl_hasType ha hp) (.inr .bv) hw (JP_hasType hr hp hq)
      have hJ : Tm.instantiate (Tm.underBinder (JP r p q)) (.inr (.bv 0)) =
          (.iter (.inr (.bv 0)) (FTP r p q (.bv 0)) : Tm ν Φ (m + 4)) := by
        simp [Tm.instantiate, underBinder_eq, Tm.rename, Tm.bsubst, Tm.upSub, Tm.up]
      rw [hJ] at e₅
      have hm₀ : HasType Φ Γ ((((β.snoc Y).snoc X).snoc A).snoc M) (.bv 0) M := .bv
      exact e₅.trans (.case (.refl (pl_hasType ha hp)) (.refl (.inl .bv)) (iter_inrP hr hp hq .bv hm₀))
  · have hm : HasType Φ Γ ((β.snoc Y).snoc M) (.bv 0) M := .bv
    have hw : HasType Φ Γ (((β.snoc Y).snoc M).snoc X) (.inr (.inl (.bv 0))) O := .inr (.inl .bv)
    exact leaf_out (pl_hasType hm hq) (.inr (.inl .bv)) hw (JP_hasType hr hp hq)

/-- The uniformity square along `inl`. -/
theorem squareP :
    Eq' (β.snoc X) (.case (bodyP r p q (.bv 0)) (.inl (.bv 0)) (.inr (Tm.underBinder (.inl (.bv 0)))))
      (Tm.instantiate (Tm.underBinder (gP r p q (.bv 0))) (.inl (.bv 0))) O := by
  have hu : Tm.underBinder (gP r p q (.bv (0 : Fin (m + 1)))) = gP r p q (.bv 0) := by
    rw [underBinder_eq, rename_gP]
    rfl
  rw [hu, underBinder_inl_bv]
  have hinst : Tm.instantiate (gP r p q (.bv 0)) (.inl (.bv 0)) =
      (.case (.inl (.bv 0)) (CgP r p q (.bv 0)) (Qk q (.bv 0)) : Tm ν Φ (m + 1)) := by
    simp [Tm.instantiate, gP, Tm.bsubst, Tm.upSub]
  rw [hinst]
  have hs : HasType Φ Γ (β.snoc X) (.bv 0) X := .bv
  have hm₀ : HasType Φ Γ ((β.snoc X).snoc M) (.bv 0) M := .bv
  have hs₀ : HasType Φ Γ ((β.snoc X).snoc X) (.bv 0) X := .bv
  have e := (case_inl (pe := pe) .bv hs (CgP_hasType hr hp hq hs₀) (Qk_hasType hq hm₀)).symm
  have hc : Tm.instantiate (CgP r p q (.bv 0)) (.bv 0) = (CgP r p q (.bv 0) : Tm ν Φ (m + 1)) := by
    simp [Tm.instantiate, Tm.bsubst]
  rw [hc] at e
  exact e

/-- **Regrouping a two-phase summand inside a dispatcher.** -/
theorem regroupP {a : Tm ν Φ m} (ha : HasType Φ Γ β a X) :
    Eq' β (.iter a (bodyP r p q (.bv 0))) (.iter (.inl a) (splitP r p q (.bv 0))) B := by
  have hh : HasType Φ Γ (β.snoc X) (.inl (.bv 0)) Y := .inl .bv
  have eU := Equiv.uniformity (pureEff := pe) ha hh (.inl .bv) (bodyP_hasType hr hp hq .bv)
    (gP_hasType hr hp hq .bv) (squareP hr hp hq)
  have hA : HasType Φ Γ β (.let₁ a (.inl (.bv 0))) Y := .let₁ ha hh
  have eC := Equiv.codiagonal (pureEff := pe) hA (FTP_hasType hr hp hq (.bv (ι := 0)))
  simp only [underBinder_FTP] at eC
  have hl : HasType Φ Γ (β.snoc X) (.inl (.bv 0)) Y := .inl .bv
  have hr' : HasType Φ Γ (β.snoc M) (.inr (.bv 0)) Y := .inr .bv
  have hia : HasType Φ Γ β (.inl a) Y := .inl ha
  have eS : Eq' β (.let₁ a (.inl (.bv 0))) (.inl a) Y :=
    (Equiv.caseBetaL ha hl hr').symm.trans (Equiv.caseEta hia)
  exact eU.trans ((Equiv.iter (.refl hA) (inner_iterP hr hp hq).symm).trans (eC.trans
    ((Equiv.iter (.refl hA) (flattenP hr hp hq)).trans (Equiv.iter eS (.refl (splitP_hasType hr hp hq .bv))))))

end Typing

end Silmaril.Isotope.LetIter.LocallyNameless.Regroup
