module

public import Silmaril.SSA.KrishnaswamiRunOrder.Conc.MetaGen.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Conc.CtxTy.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Conc.SafetySound.Thms

public section
namespace SSA.CASTypedContext.Proofs

open Nom Designated.Ref Designated.Ref.SafeRel
open scoped ProdAlg
variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {d : S.BaseDes} {n : S.ThrDes}
  {W : Type} [NomSepAlg A W] {I : Interpretation A d W} {T : ThrModel I n}
  {Sg : Specified.Ref.OpSpecs T} {𝓔 : CEffAlg T} {Ax : CAx T} {R : Bool → Ref.CRuleD16 → Prop}
  {Γ Δ : Ctx S} {ξ : Comp Γ} {ζ : Comp Δ} {l : S.LTy}
  {L : LTyR T.parts Γ l} {P : CAssn T Γ} {r : CTm T Γ ξ l .reg}

private theorem renamed {H : Designated.Ref.SafeRel T} (hr : H.ValidReg L r P) (ρ : MRen ξ ζ) :
    H.ValidReg (L.ren ρ.all) (r.ren ρ) (P.ren ρ.all) := by
  intro γ q hq D hD hK
  have e : T.parts.renEnv ρ.all γ = I.renEnv ρ.all γ := by
    rw [← Interpretation.substEnv_ofRen, ← Interpretation.substEnv_ofRen, T.substEnv_eq]
  have hsub : supp (𝔸 := A) (I.renEnv ρ.all γ) ⊆ supp γ :=
    supp_subset fun π hπ => by rw [← I.renEnv_smul, smul_eq_of_fixes_supp hπ]
  rw [CTm.den_ren, show (L.ren ρ.all).at γ = L.at (I.renEnv ρ.all γ) from
    funext fun x => by simp only [LTyR.ren, LTyR.at_map, e]]
  exact hr _ q (by rw [← e]; exact hq) D (hsub.trans hD) hK

private theorem set_sub {L M : LTyR T.parts Γ l} (h : L.set Fx.none = M.set Fx.none)
    (γ : I.env Γ) (x : I.lab l) : L.at γ x ⊆ M.at γ x := by
  rw [← LTyR.at_set L Fx.none, h, LTyR.at_set]

private def Plugged (H : Designated.Ref.SafeRel T) (r : CTm T Γ ξ l .reg) : CCtxJ T Γ ξ l → Prop
  | .lab L C M => H.ValidLab L (C.plug r) M
  | .reg L C F => H.ValidReg L (C.plug r) F

variable (𝒮 : Specified.Ref.Safety.Moded T Sg)
  (hrules : ∀ c, R false c → Ref.CRuleD16.NoRoInv c)
include hrules

private theorem plugged {J : CCtxJ T Γ ξ l} (der : RunOrder.Ref.CCtxDer Sg 𝓔 Ax R L P J) :
    ∀ {r : CTm T Γ ξ l .reg}, (𝒮.rel .part).ValidReg L r P →
      Plugged (𝒮.rel .part).toSafeRel r J := by
  let H := 𝒮.rel .part
  have go := @RunOrder.Ref.CDerOn.safeIn A _ _ S d n W _ I T 𝓔 Sg Ax 𝒮 R
    (fun h => (hrules _ h).1 rfl) (fun h => (hrules _ h).2.1 rfl) (fun h => (hrules _ h).2.2 rfl)
  induction der <;> intro r hr
  case hole => exact hr
  case conseq h ih => exact ValidReg.conseq (ih hr) h
  case narrowReg h ih => exact ValidReg.narrow H.cons (ih hr) h.sound.1
  case or ih ih' => exact ValidReg.or (ih hr) (ih' hr)
  case bot => exact ValidReg.bot
  case frameReg F ih => exact ValidReg.frame H.frame (ih hr) F
  case effReg h ih => exact ValidReg.narrow H.cons (ih hr) (set_sub h)
  case subLab h ih => exact ValidLab.sub (ih hr) h.sound.1
  case narrowLab h ih => exact ValidLab.narrow H.cons (ih hr) h.sound.1
  case frameLab F ih => exact ValidLab.frame H.frame (ih hr) F
  case effLab h g ih => exact ValidLab.narrow H.cons (ValidLab.sub (ih hr) (set_sub g.symm)) (set_sub h)
  case meet ih ih' => exact ValidLab.meet (ih hr) (ih' hr)
  case ex B C F _ ih =>
    refine ValidReg.ex H.forget H.knMono ?_
    rw [show (C.plug r).wkG (A := B) = _ from C.plug_ren r MRen.wkG]
    exact ih (renamed hr _)
  case exLab B C M _ ih =>
    refine ValidLab.ex H.forget H.knMono ?_
    rw [show (C.plug r).wkG (A := B) = _ from C.plug_ren r MRen.wkG]
    exact ih (renamed hr _)
  case fst ih => exact ValidLab.fst (ih hr)
  case snd ih => exact ValidLab.snd (ih hr)
  case pairL h ih => exact ValidLab.pair (ih hr) (go h)
  case pairR h _ ih => exact ValidLab.pair (go h) (ih hr)
  case lam φ _ ih => exact ValidLab.lam φ (ih hr)
  case fixL h ih => exact ValidLab.fix (H.loop rfl) H.seq (ih hr) (go h)
  case fixR h _ ih => exact ValidLab.fix (H.loop rfl) H.seq (go h) (ih hr)
  case sletLabL h ih => exact ValidLab.slet H.seq (ih hr) (go h)
  case sletLabR h _ ih => exact ValidLab.slet H.seq (go h) (ih hr)
  case app v ih => exact ValidReg.app (ih hr) v
  case let_ ih => exact ValidReg.let_ (ih hr)
  case letpair ih => exact ValidReg.letpair (ih hr)
  case op hs he _ ih => exact Specified.Ref.SafeRel.ValidReg.op (H.op _) _ _ _ hs he (ih hr)
  case opFresh hf hs he _ ih => exact Specified.Ref.SafeRel.ValidReg.opFresh (H.op _) hf _ _ _ hs he (ih hr)
  case caseL h ih => exact ValidReg.case (ih hr) (go h)
  case caseR h _ ih => exact ValidReg.case (go h) (ih hr)
  case sletRegL h ih => exact ValidReg.slet H.seq (ih hr) (go h)
  case sletRegR h _ ih => exact ValidReg.slet H.seq (go h) (ih hr)
  case observe hf ho _ ih => exact ValidReg.observe H.observe _ hf ho (ih hr)
  case forkL hp he hq _ h ih =>
    exact ValidReg.fork (H.fork rfl) hq (ValidReg.conseq (ih hr) (hp.and_ceil_entails he)) (go h)
  case forkR hp he hq h _ ih =>
    exact ValidReg.fork (H.fork rfl) hq (ValidReg.conseq (go h) (hp.and_ceil_entails he)) (ih hr)
  case join ih => exact ValidReg.join (H.join rfl) (ih hr)
  case detach he _ ih => exact ValidReg.detach H.detach he (ih hr)
  case newlock hp _ ih => exact ValidReg.newlock H.newlock hp (by intro h; cases h) (ih hr)
  case acquire ih => exact ValidReg.acquire H.acquire (by intro h; cases h) (ih hr)
  case release ih => exact ValidReg.release H.release (by intro h; cases h) (ih hr)
  case destroy ih => exact ValidReg.destroy H.destroy (ih hr)

theorem valid_plug {k : S.LTy} {C : CCtx T Γ ξ l Δ ζ k .reg} {M : LTyR T.parts Δ k}
    {F : CAssn T Δ} (h : RunOrder.Ref.CCtxDer Sg 𝓔 Ax R L P (.reg M C F))
    (hr : (𝒮.rel .part).ValidReg L r P) : (𝒮.rel .part).ValidReg M (C.plug r) F :=
  plugged 𝒮 hrules h hr

end SSA.CASTypedContext.Proofs
