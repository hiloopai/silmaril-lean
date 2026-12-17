module

public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.MetaRules.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.SafetySound.Thms

/-!
Neel Krishnaswami, *ssa-v2*, `lean/SSA/Generic/Calculus/Conc/SafetySound.lean`
at `029ee33c7f2a022ced9aab709519aa7b191b8c63`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.V029ee33c

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩} {𝓔 : CEffAlg T} {𝒪 : Specified.Ref.OpSpecs T} {Ax : CAx T}

theorem CStep.proof_safeIn (𝒮 : Specified.Ref.Safety.Moded T 𝒪) {X : CJudg T 𝓔 → Prop} {c : CRule}
    {b : Bool} (hro : c ≠ .roInv) (hroT : c ≠ .roInvTot) (hee : c ≠ .eqEffectReg)
    (hee' : c ≠ .eqEffectLab)
    (hX : ∀ j, X j → j.TySafeIn 𝒮) {j : CJudg T 𝓔} (h : CStep 𝒪 𝓔 Ax X c b j) :
    j.TySafeIn 𝒮 := by
  cases h with
  | stoup μ => exact SafeRel.ValidLab.stoup (𝒮.rel μ).ret _
  | fst μ h => exact SafeRel.ValidLab.fst (hX _ h)
  | snd μ h => exact SafeRel.ValidLab.snd (hX _ h)
  | pair μ h h' => exact SafeRel.ValidLab.pair (hX _ h) (hX _ h')
  | top μ => exact SafeRel.ValidLab.top
  | lam μ h => exact SafeRel.ValidLab.lam _ (hX _ h)
  | fix h h' =>
    exact SafeRel.ValidLab.fix ((𝒮.rel .part).loop rfl) (𝒮.rel .part).seq (hX _ h) (hX _ h')
  | fixTotal ρ hρ hwf h h' =>
    exact SafeRel.ValidLab.fixT ((𝒮.rel .tot).loopT rfl) (𝒮.rel .tot).seq (𝒮.rel .tot).knMono
      ρ hρ hwf (hX _ h) (hX _ h')
  | forgetLab h => exact 𝒮.forgetLab (hX _ h)
  | sletLab μ h h' => exact SafeRel.ValidLab.slet (𝒮.rel μ).seq (hX _ h) (hX _ h')
  | subLab μ h hM => exact SafeRel.ValidLab.sub (hX _ h) hM.sound.1
  | narrowLab μ h hL => exact SafeRel.ValidLab.narrow (𝒮.rel μ).cons (hX _ h) hL.sound.1
  | meet μ h h' => exact SafeRel.ValidLab.meet (hX _ h) (hX _ h')
  | frameLab μ h F => exact SafeRel.ValidLab.frame (𝒮.rel μ).frame (hX _ h) F
  | exLab μ h => exact SafeRel.ValidLab.ex (𝒮.rel μ).forget (𝒮.rel μ).knMono (hX _ h)
  | app μ h v hφ => exact SafeRel.ValidReg.app (hX _ h) v
  | let_ μ h => exact SafeRel.ValidReg.let_ (hX _ h)
  | letpair μ h => exact SafeRel.ValidReg.letpair (hX _ h)
  | case μ h h' => exact SafeRel.ValidReg.case (hX _ h) (hX _ h')
  | abort μ v => exact SafeRel.ValidReg.abort v
  | sletReg μ h h' => exact SafeRel.ValidReg.slet (𝒮.rel μ).seq (hX _ h) (hX _ h')
  | conseq μ h hP => exact SafeRel.ValidReg.conseq (hX _ h) hP
  | narrowReg μ h hL => exact SafeRel.ValidReg.narrow (𝒮.rel μ).cons (hX _ h) hL.sound.1
  | or μ h h' => exact SafeRel.ValidReg.or (hX _ h) (hX _ h')
  | bot μ => exact SafeRel.ValidReg.bot
  | frameReg μ h F => exact SafeRel.ValidReg.frame (𝒮.rel μ).frame (hX _ h) F
  | exReg μ h => exact SafeRel.ValidReg.ex (𝒮.rel μ).forget (𝒮.rel μ).knMono (hX _ h)
  | forgetReg h => exact 𝒮.forgetReg (hX _ h)
  | op μ a v e hside hex h =>
    exact Specified.Ref.SafeRel.ValidReg.op ((𝒮.rel μ).op _) a v e hside hex (hX _ h)
  | opFresh μ a v e hf hside hex h =>
    exact Specified.Ref.SafeRel.ValidReg.opFresh ((𝒮.rel μ).op _) hf a v e hside hex (hX _ h)
  | observe μ e hf ho h => exact SafeRel.ValidReg.observe (𝒮.rel μ).observe e hf ho (hX _ h)
  | fork hΦ hent hP hc hr =>
    exact SafeRel.ValidReg.fork ((𝒮.rel .part).fork rfl) hP
      (SafeRel.ValidReg.conseq (hX _ hc) (hΦ.and_ceil_entails hent)) (hX _ hr)
  | forkTotal hΦ hent hP hH hc hr =>
    exact SafeRel.ValidReg.forkT ((𝒮.rel .tot).forkT rfl) hP hH
      (SafeRel.ValidReg.conseq (hX _ hc) (hΦ.and_ceil_entails hent)) (hX _ hr)
  | join h => exact SafeRel.ValidReg.join ((𝒮.rel .part).join rfl) (hX _ h)
  | joinTotal hb h => exact SafeRel.ValidReg.joinT ((𝒮.rel .tot).joinT rfl) hb (hX _ h)
  | detach μ he h => exact SafeRel.ValidReg.detach (𝒮.rel μ).detach he (hX _ h)
  | newlock μ hR hH h => exact SafeRel.ValidReg.newlock (𝒮.rel μ).newlock hR hH (hX _ h)
  | acquire μ hb h => exact SafeRel.ValidReg.acquire (𝒮.rel μ).acquire hb (hX _ h)
  | acquire1 μ hb h => exact SafeRel.ValidReg.acquire (𝒮.rel μ).acquire hb (hX _ h)
  | release μ hH h => exact SafeRel.ValidReg.release (𝒮.rel μ).release hH (hX _ h)
  | destroy μ h => exact SafeRel.ValidReg.destroy (𝒮.rel μ).destroy (hX _ h)
  | subEffectReg μ h hle =>
    have h1 := hX _ h
    exact h1
  | thenReg μ h δ => exact SafeRel.ValidReg.then_ (𝒮.rel μ).cons (hX _ h) _
  | thenLab μ h δ => exact SafeRel.ValidLab.then_ (𝒮.rel μ).cons (hX _ h) (𝓔.fx δ)
  | roInv => exact absurd rfl hro
  | roInvTot => exact absurd rfl hroT
  | eqEffectReg => exact absurd rfl hee
  | eqEffectLab => exact absurd rfl hee'
  | _ => exact trivial

section On

variable (𝒮 : Specified.Ref.Safety.Moded T 𝒪) {R : Bool → CRule → Prop} (hRo : CRule.NoRo R)
  (hR : ∀ b, ¬ R b .eqEffectReg) (hR' : ∀ b, ¬ R b .eqEffectLab)

include hRo hR hR'

theorem CDerOn.proof_safeIn {j : CJudg T 𝓔} (h : CDerOn 𝒪 𝓔 Ax R j) : j.TySafeIn 𝒮 := by
  refine CDerOn.induction_step (motive := fun j => j.TySafeIn 𝒮) (fun c b j hc hs => ?_) h
  refine CStep.proof_safeIn 𝒮 ?_ ?_ ?_ ?_ (fun _ hj => hj.2) hs
  · rintro rfl
    cases hs
    exact hRo.1 hc
  · rintro rfl
    cases hs
    exact hRo.2 hc
  · rintro rfl
    cases hs
    exact hR _ hc
  · rintro rfl
    cases hs
    exact hR' _ hc

end On

end Ref

end SSA.V029ee33c
