module

public import Silmaril.SSA.Conservativity.Sequential
import Silmaril.Proofs.SSA.Conservativity.Simulation
import Silmaril.Proofs.SSA.Conservativity.Conway

public section

namespace SSA.Conservativity.Sequential.Proofs

open Ref Nom SepAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Sg : Specs I} {E : EffAlg I} {Γ : Ctx S} {l k : S.LTy} {p : S.CTy}

private theorem narrow (L : LTyR I Γ l) (F : Assn I Γ)
    (h : ∀ γ e, (Assn.top.star F).sat γ ⊆ L.at γ e) :
    SubD L ((exits I Γ Fx.none l).star F) := by
  induction L with
  | top => exact .top
  | arr A P φ => exact .arr (fun γ => h γ.1 γ.2) (Fx.le_none _)
  | prod L M ih ik => exact .prod (ih fun γ e => h γ (.inl e)) (ik fun γ e => h γ (.inr e))

private theorem widen (M : LTyR I Γ k) (F : Assn I Γ)
    (h : ∀ γ e, M.at γ e ⊆ (Assn.top.star F).sat γ) :
    SubD ((exits I Γ Fx.none k).star F) (M.set Fx.none) := by
  induction M with
  | top => exact .top
  | arr A P φ => exact .arr (fun γ => h γ.1 γ.2) (Fx.le_refl _)
  | prod L M ih ik => exact .prod (ih fun γ e => h γ (.inl e)) (ik fun γ e => h γ (.inr e))

theorem framed_reg (fp : FreePre Sg) (g : Grades E) {r s : Reg S Γ l} (he : LEqv r s)
    {L : LTyR I Γ l} {P : Assn I Γ} (F : Assn I Γ) (hin : P.Entails (Assn.top.star F))
    (hout : ∀ γ e, (Assn.top.star F).sat γ ⊆ L.at γ e) :
    Der Sg E (.eqReg L (embed I r) (embed I s) P) :=
  .conseqEq (.narrowEq (.frameEq (lift fp g he) F) (narrow L F hout)) hin

theorem framed_lab (fp : FreePre Sg) (g : Grades E) {t u : Lbl S Γ l k} (he : LEqv t u)
    {L : LTyR I Γ l} {M : LTyR I Γ k} (F : Assn I Γ)
    (hin : ∀ γ e, M.at γ e ⊆ (Assn.top.star F).sat γ)
    (hout : ∀ γ e, (Assn.top.star F).sat γ ⊆ L.at γ e) :
    Der Sg E (.eqLab L (embed I t) (embed I u) M) :=
  .effEqLab (.subEq (.narrowEqLab (.frameEqLab (lift fp g he) F) (narrow L F hout))
    (widen M F hin)) rfl (LTyR.set_set _ _ _)

open scoped ProdAlg

variable {T : ThrModel I} {𝓔 : CEffAlg T} {Ax : CAx T} {b : Bool}

private theorem plain_exits (T : ThrModel I) (Γ : Ctx S) (l : S.LTy) :
    plain T Γ l = exits T.parts Γ Fx.none l := by
  induction l with
  | arr _ | top => rfl
  | prod l k ih ik => exact congrArg₂ LTyR.prod ih ik

theorem conway_framed_reg (fp : FreePre Sg) {r s : Reg S Γ l} (he : Conway r s)
    {L : LTyR T.parts Γ l} {P : CAssn T Γ} (F : CAssn T Γ) (hin : P.Entails (Assn.top.star F))
    (hout : ∀ γ e, (Assn.top.star F).sat γ ⊆ L.at γ e) :
    CDer Sg 𝓔 Ax (.eqReg b L (r.emb T) (s.emb T) P) := by
  have h := Conservativity.Proofs.conway_cder (𝓔 := 𝓔) (Ax := Ax) (b := b) fp he
  simp only [plainEq, plain_exits] at h
  exact .eqConseq (.eqNarrowReg (.eqFrameReg h F) (narrow L F hout)) hin

theorem conway_framed_lab (fp : FreePre Sg) {t u : Lbl S Γ l k} (he : Conway t u)
    {L : LTyR T.parts Γ l} {M : LTyR T.parts Γ k} (F : CAssn T Γ)
    (hin : ∀ γ e, M.at γ e ⊆ (Assn.top.star F).sat γ)
    (hout : ∀ γ e, (Assn.top.star F).sat γ ⊆ L.at γ e) :
    CDer Sg 𝓔 Ax (.eqLab b L (t.emb T) (u.emb T) M) := by
  have h := Conservativity.Proofs.conway_cder (𝓔 := 𝓔) (Ax := Ax) (b := b) fp he
  simp only [plainEq, plain_exits] at h
  exact .effLab (.eqSubLab (.eqNarrowLab (.eqFrameLab h F) (narrow L F hout))
    (widen M F hin)) rfl (LTyR.set_set _ _ _)

end SSA.Conservativity.Sequential.Proofs
